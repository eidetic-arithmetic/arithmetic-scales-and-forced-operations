"""Replay exact denominator, signed-digit, and one-sided valuation checks."""

from fractions import Fraction
from itertools import permutations, product
from math import gcd

from elliptic_divisors import (
    FourierSupport, centered_packing_bound, denominator_records, excludes_reorder,
    hasse_prime_bound, infer_recurrence_polynomial, minimum_packing_dimension, one_sided_jumps, ramanujan_sum,
    relative_coefficient_divisors, sorted_digit_bound, valuation,
)
from elliptic_windows import P, add, consecutive, multiple


def curve_count(prime):
    squares = {y * y % prime for y in range(1, prime)}
    return 1 + sum(1 if (v := (x**3 - 2) % prime) == 0 else 2 if v in squares else 0
                   for x in range(prime))


def check_denominators(records):
    known = [1, 10, 171, 383, 12660211, 13246967, 58809175344521, 113259286337279]
    assert [r.primitive_part for r in records[:8]] == known
    point = P
    used = 1
    for r in records:
        x = point[0]
        assert x.denominator == r.denominator_root**2
        assert r.denominator_root % r.primitive_part == 0 and gcd(r.primitive_part, used) == 1
        residual = r.denominator_root // r.primitive_part
        while residual > 1:
            shared = gcd(residual, used)
            assert shared > 1
            residual //= shared
        used *= r.denominator_root
        point = add(point, P)
    # These primes certify actual ranks of apparition, and direct point
    # counts on the tiny good reductions verify the Hasse comparison.
    witnesses = {2: 5, 3: 19, 4: 383, 5: 29, 6: 43, 7: 7, 8: 23}
    for n, p in witnesses.items():
        assert next(r.index for r in records if r.denominator_root % p == 0) == n
        count = curve_count(p)
        assert count % n == 0 and (count - p - 1)**2 <= 4 * p and p >= hasse_prime_bound(n)
    assert all(3 * hasse_prime_bound(n) >= n for n in range(6, 2000))
    relative = relative_coefficient_divisors((1, 3, 4), records)
    assert relative[4] % 25 == 0 and records[3].coefficient_divisor % 25 != 0
    print(f"Denominators: primitive parts certified by gcd at all 42 multiples; first eight {tuple(known)}")
    print("Good reductions: seven ranks checked by exact denominator scans and point counts; omitting index 2 makes 5 available again at index 4")


def check_fourier():
    cases = (
        ((1,), 2), ((2,), 2), ((1, 2), 3), ((3,), 3), ((2, 3), 5),
        ((2, 5), 7), ((3, 4, 6), 9), ((2, 3, 5), 10), ((2, 3, 4, 5), 13),
    )
    for orders, want in cases:
        support = FourierSupport(orders)
        inferred = infer_recurrence_polynomial(
            [sum((d + 1) * ramanujan_sum(d, i) for d in orders)
             for i in range(2 * support.dimension + 3)],
            support.dimension,
        )
        assert inferred == tuple(int(support.polynomial.nth(i)) for i in range(support.dimension + 1))
        relation = support.shortest_relation(want)
        assert relation is not None and len(relation) == want and any(relation)
        assert all(abs(c) <= 1 for c in relation) and support.relation(relation)
        assert all(value == 0 for value in support.norms(relation).values())
        assert support.shortest_relation(want - 1) is None
        # Smallest cases also use literal exhaustive ternary tests.
        if want <= 7:
            assert not any(any(c) and support.relation(c) for c in product((-1, 0, 1), repeat=want - 1))
    signed = FourierSupport((1, 2, 3, 5))
    assert signed.norms((1, -1)) == {1: 0, 2: 2, 3: 3, 5: 5}
    assert signed.evaluations((0, signed.period, 2 * signed.period))[0] == signed.evaluations((0, 0, 0))[0]

    # Two anomalous initial values are allowed by a zero root of
    # multiplicity two, even though the later values are all constant.
    p, q, r = (point[0] for point in consecutive(1, 3))
    samples = p, q, r, r, r, r, r
    assert infer_recurrence_polynomial(samples, 3) == (0, 0, -1, 1)
    assert infer_recurrence_polynomial(samples[2:], 1) == (-1, 1)
    print("Fourier supports: nine exact recurrence and ternary checks; orders (2,3), (2,3,5), (2,3,4,5) first admit ternary relations at 5, 10, 13")
    print("Integral norms of 1-T on orders (1,2,3,5) are (0,2,3,5); a separate exact Hankel check retains the nilpotent zero root")


def check_reordered(records):
    for orders, start, length in (((2, 3), 2, 5), ((2, 3, 5), 3, 10), ((2, 3, 4, 5), 6, 13)):
        support = FourierSupport(orders)
        relation = support.shortest_relation(length)
        assert excludes_reorder(range(start, start + length), relation, records)
        recurrence = tuple(int(support.polynomial.nth(i)) for i in range(support.dimension + 1))
        assert excludes_reorder(range(start, start + len(recurrence)), recurrence, records)
        assert max(map(abs, recurrence)) > 1
    r = FourierSupport((2, 3)).shortest_relation(5)
    values = [x for x, _ in consecutive(2, 5)]
    assert all(sum(a * x for a, x in zip(r, p)) for p in permutations(values))
    # Prefix includes x(P), which has no primitive denominator, but the
    # largest active index of this four-term identity is necessarily >=4.
    assert excludes_reorder(range(1, 6), r, records)
    print("Reordered intervals: all permutations excluded for ternary lengths 5, 10, 13, and for weighted recurrence lengths 4, 8, 10")


def check_packing(records):
    cases = ((2, 10, 7), (4, 10, 7), (6, 20, 15), (10, 26, 17), (20, 42, 23))
    for first, last, expected in cases:
        length = last - first + 1
        digits = sorted_digit_bound(range(first, last + 1), records)
        assert minimum_packing_dimension(length, digits) == expected
        population, volume = centered_packing_bound(expected - 1, length, digits)
        assert population > volume
        population, volume = centered_packing_bound(expected, length, digits)
        assert population <= volume
    assert sorted_digit_bound(range(6, 21), records) == 513127310073606144900
    print("Centered packing: intervals [2,10], [4,10], [6,20], [10,26], [20,42] require dimensions at least 7, 7, 15, 17, 23")


def check_valuation_jumps():
    coefficients = (1, 1, 25, 25)
    samples = [Fraction(1)] * 3
    for i in range(10):
        samples.append(-sum(c * x for c, x in zip(coefficients, samples[i:i + 3])) / coefficients[-1])
    jumps = one_sided_jumps(samples, coefficients, 5, start=3, jumps=4)
    assert all(j.pivot == 1 and 0 < j.after - j.before <= 2 for j in jumps)
    assert jumps[0].after == 5 and valuation(samples[4], 5) == 0
    assert all(j.new_valuation < j.old_valuation for j in jumps)
    # Actual multiples at rank two modulo five have successive strict
    # denominator jumps. They are tested independently of the sample recurrence.
    positions = tuple(2 * 5**i for i in range(4))
    levels = tuple(valuation(multiple(n)[0], 5) for n in positions)
    assert levels == (-2, -4, -6, -8)
    assert valuation(P[0], 5) == 0
    print(f"One-sided recurrence: rightmost unit at 1 forces record positions {(3, *(j.after for j in jumps))}; position 4 is integral")
    print(f"Actual elliptic jumps: n={positions} gives v_5(x(nP))={levels}")


if __name__ == "__main__":
    data = denominator_records(42)
    check_denominators(data)
    check_fourier()
    check_reordered(data)
    check_packing(data)
    check_valuation_jumps()

"""Exact scalar unit-step checks against independent simplex assignments."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from sympy import Matrix

from instruction_weights import order_by_smith
from unit_step import UnitStepAnalysis, UnitStepCover, analyze_unit_step


def pair_covers(support, degree):
    """Enumerate width-two covers by Cramer's rule at two distinct exponents."""
    support = set(support) - {0}
    anchor = min(support)
    targets = tuple(pair for value in support - {anchor} for pair in ((anchor, value), (value, anchor)))
    simplex = tuple((i, j) for i, j in product(range(degree + 1), repeat=2) if 0 < i + j <= degree)
    checked = set()
    covers = set()
    for (a, b), (c, d) in combinations(simplex, 2):
        determinant = a * d - b * c
        if not determinant:
            continue
        for first, second in targets:
            x, y, q = d * first - b * second, a * second - c * first, determinant
            common = gcd(x, y, q)
            signed_common = common if q > 0 else -common
            x, y = sorted((x // signed_common, y // signed_common))
            q //= signed_common
            key = x, y, q
            if key in checked:
                continue
            checked.add(key)
            images = {i * x + j * y for i, j in simplex}
            if all(q * value in images for value in support):
                covers.add((Fraction(x, q), Fraction(y, q)))
    return covers


def replay(support, cover, indices=(-2, -1, 0, 1, 4)):
    """Evaluate records exactly in the radical power basis over Q."""
    q = cover.denominator
    generator_powers = cover.radical_powers
    for j in indices:
        state = tuple(j * exponent for exponent in generator_powers)
        updated = tuple(exponent - step for exponent, step in zip(state, generator_powers))
        assert updated == tuple((j - 1) * exponent for exponent in generator_powers)
        coefficients = Counter()
        for powers, coefficient in cover.decoder.items():
            value, radical_power = divmod(sum(a * b for a, b in zip(powers, state)), q)
            coefficients[radical_power] += coefficient * Fraction(2) ** value
        assert coefficients == {0: sum(Fraction(2) ** (j * exponent) for exponent in support)}


def check_certificates(analysis, *, indices=(-2, -1, 0, 1, 4)):
    support = tuple((value,) for value in analysis.support)
    for cover in analysis.covers:
        assert max(map(sum, cover.monomials)) <= analysis.degree
        assert len(set(cover.weights)) == analysis.width
        assert all(cover.weights)
        assert tuple(sum(a * b for a, b in zip(row, cover.weights)) for row in cover.monomials) == analysis.support
        assert order_by_smith(cover.monomials, support, {2: (1,)}) == cover.denominator
        replay(analysis.support, cover, indices)


def smallest_cases():
    primitive = (-1, 1, 3)
    analysis = analyze_unit_step(primitive, 2)
    assert analysis.width == 2
    cover, = analysis.covers
    assert cover.weights == (Fraction(-1, 2), Fraction(3, 2))
    assert cover.monomials == ((2, 0), (1, 1), (0, 2))
    assert analysis.field_degree_generators == (2,)
    assert analysis.minimum_field_degree == 2
    assert all((analysis.cover_for_degree(d) is not None) == (d % 2 == 0) for d in range(1, 17))
    assert not any(all(w.denominator == 1 for w in pair) for pair in pair_covers(primitive, 2))
    check_certificates(analysis)
    # Three integral registers supply the matching lower and upper widths over Q.
    replay(primitive, UnitStepCover(tuple(map(Fraction, primitive)), ((1, 0, 0), (0, 1, 0), (0, 0, 1))))
    print("S={-1,1,3}, b=2: unique weights (-1/2,3/2), successful field degrees exactly even, Q width three")

    trials = 0
    forced = []
    for size in range(1, 4):
        for support in combinations((-3, -2, -1, 1, 2, 3), size):
            if gcd(*support) != 1:
                continue
            result = analyze_unit_step(support, 2)
            rank_one = {Fraction(support[0], power) for power in (1, 2)
                        if set(support) <= {Fraction(support[0], power), Fraction(2 * support[0], power)}}
            if rank_one:
                assert result.width == 1
                assert {case.weights[0] for case in result.covers} == rank_one
            else:
                two_register = pair_covers(support, 2)
                assert result.width == (2 if two_register else size)
                if result.width == 2:
                    assert {case.weights for case in result.covers} == two_register
            check_certificates(result)
            if not result.cover_for_degree(1):
                forced.append(support)
            trials += 1
    assert forced == [(-3, -1, 1), primitive]
    for support in ((-1, 1, 3), (-3, -2, -1, 1, 2, 3), (-13, 0, 4)):
        result = analyze_unit_step(support, 1)
        assert result.width == sum(value != 0 for value in support)
        assert result.field_degree_generators == (1,)
        check_certificates(result)
    print(f"checked all {trials} primitive supports of size at most three in radius three. Only the two reflections fail over Q")


def arbitrary_degrees():
    degrees = (2, 3, 4, 5, 7, 11)
    for b in degrees:
        gap = b * b + 1
        for samples in (tuple(range(b + 1)), (0, 1, b)):
            support = tuple(1 + j * gap for j in samples)
            result = analyze_unit_step(support, b)
            assert result.width == 2 and result.field_degree_generators == (b,)
            cover, = result.covers
            expected = (Fraction(1, b), gap + Fraction(1, b))
            assert cover.weights == expected and pair_covers(support, b) == {expected}
            assert cover.monomials == tuple((b - j, j) for j in samples)
            check_certificates(result)
            assert all((result.cover_for_degree(d) is not None) == (d % b == 0) for d in range(1, 3 * b + 1))
            # The final high exponent can occupy an extra register over Q.
            integral = UnitStepCover(tuple(map(Fraction, (1, gap, support[-1]))),
                                     tuple((1, j, 0) for j in samples[:-1]) + ((0, 0, 1),))
            replay(support, integral)
    print(f"three-term samples and full progressions force successful degrees to be exactly multiples of b for b={degrees}")


def collisions_and_degree_choices():
    result = analyze_unit_step((-83, -73, -53, -42, -3, 8, 77), 6)
    assert result.width == 3 and len(result.covers) == 17
    assert {cover.denominator for cover in result.covers} == {2}
    cover = next(cover for cover in result.covers if cover.radical_powers == (-41, -21, 39))
    fiber = {(i, j, k) for i, j, k in product(range(7), repeat=3)
             if i + j + k <= 6 and -41 * i - 21 * j + 39 * k == -166}
    assert fiber == {(5, 0, 1), (2, 4, 0)}
    check_certificates(result)
    print("the degree-six collision example has 17 optimum triples, all excluding rational unit steps")

    result = analyze_unit_step((0, 1, 2, 5), 2)
    assert result.width == 2
    assert {cover.denominator for cover in result.covers} == {1, 2}
    assert result.field_degree_generators == (1,)
    assert all(cover.monomials[0] == (0, 0) for cover in result.covers)
    assert result.cover_for_degree(1).denominator == 1
    check_certificates(result)
    print("S={0,1,2,5} retains both denominator 1 and 2 covers, with every extension degree successful")


def nonprincipal_degrees():
    points = ((1, 2, 1), (2, 4, 3), (4, 3, 0), (4, 6, 0), (5, 3, 4), (5, 4, 4))
    degree, base, rank = 12, 100001, 3
    # For widths at most rank, expand each augmented minor in powers of
    # base. Hadamard on each cofactor bounds each coefficient by the
    # displayed expression, so a zero minor has all coefficients zero.
    assert base > (rank + 1) * max(abs(x) for p in points for x in p) * degree**rank
    packing = Matrix([1, base, base**2])
    pairs = sorted((int((Matrix([p]) * packing)[0]), p) for p in points)
    support, rows = map(tuple, zip(*pairs))
    target = Matrix(rows)
    assert gcd(*support) == 1 and len(set(support)) == len(points)

    # A scalar cover of width at most rank must therefore span the target
    # columns, forcing width rank. Its monomial matrix has the form target*A.
    # The unimodular anchor forces A to be integral. Enumerate its columns
    # by their three anchor values and retain independent triples.
    anchor = Matrix([(1, 2, 1), (5, 3, 4), (5, 4, 4)])
    assert abs(anchor.det()) == 1
    inverse = anchor.inv()
    columns = {}
    for values in product(range(degree + 1), repeat=rank):
        column = inverse * Matrix(values)
        projected = tuple(target * column)
        if any(column) and min(projected) >= 0 and max(projected) <= degree:
            columns[tuple(column)] = projected
    assert len(columns) == 25
    found = {}
    for keys in combinations(sorted(columns), rank):
        if max(map(sum, zip(*(columns[key] for key in keys)))) > degree:
            continue
        matrix = Matrix.hstack(*(Matrix(key) for key in keys))
        if not matrix.det():
            continue
        weights = tuple(map(Fraction, matrix.inv() * packing))
        monomials = tuple(tuple(map(int, row)) for row in (target * matrix).tolist())
        found[keys] = UnitStepCover(weights, monomials)
    assert set(found) == {
        ((-1, 2, 0), (0, 0, 1), (1, 0, 0)),
        ((0, 0, 1), (1, 1, -2), (2, -1, 0)),
    }
    result = UnitStepAnalysis(support, degree, rank, tuple(found.values()))
    assert result.field_degree_generators == (2, 3)
    assert all((result.cover_for_degree(d) is not None) == (d % 2 == 0 or d % 3 == 0) for d in range(1, 25))
    check_certificates(result, indices=(0,))

    # All but one observation term use the three integral coordinate
    # weights at degree 12. A fourth register stores the exceptional term.
    outside = tuple(j for j, row in enumerate(rows) if sum(row) > degree)
    (index,) = outside
    monomials = tuple((*row, 0) if j != index else (0, 0, 0, 1) for j, row in enumerate(rows))
    integral = UnitStepCover(tuple(map(Fraction, (*packing, support[index]))), monomials)
    assert max(map(sum, monomials)) <= degree
    assert tuple(sum(x * y for x, y in zip(row, integral.weights)) for row in monomials) == support
    replay(support, integral, indices=(0,))
    print(f"packed support with M={base}: {support}")
    print("six packed exponents at b=12: 25 possible columns give two optimum triples, successful degrees 2N ∪ 3N, Q width four")


if __name__ == "__main__":
    smallest_cases()
    arbitrary_degrees()
    collisions_and_degree_choices()
    nonprincipal_degrees()

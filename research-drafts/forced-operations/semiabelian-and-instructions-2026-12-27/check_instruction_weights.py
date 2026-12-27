from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

from sympy import Matrix
from sympy.matrices.exceptions import NonInvertibleMatrixError

from instruction_weights import (
    minimum_weights,
    monomial_fibers,
    one_instruction,
    order_by_smith,
    prime_valuations,
    test_decoders,
)


def direct_weights(exponents, degree):
    """Independent small oracle by inverting all possible basis assignments."""
    support = tuple(alpha for alpha in exponents if any(alpha))
    for width in range(len(support[0]), len(support) + 1):
        simplex = tuple(u for u in product(range(degree + 1), repeat=width)
                        if 0 < sum(u) <= degree)
        if len(simplex) < len(support):
            continue
        found = set()
        for selected in combinations(support, width):
            target = Matrix(selected)
            for rows in product(simplex, repeat=width):
                try:
                    weights = Matrix(rows).inv() * target
                except NonInvertibleMatrixError:
                    continue
                weights = tuple(sorted(tuple(map(Fraction, row)) for row in weights.tolist()))
                images = {tuple(sum(a * row[j] for a, row in zip(u, weights))
                                for j in range(len(support[0]))) for u in simplex}
                if set(support) <= images:
                    found.add(weights)
        if found:
            return width, tuple(sorted(found))
    raise AssertionError("expected at least the tuple with one coordinate per support element")


def independent_sets():
    checked = 0
    for size in (2, 3):
        for support in combinations(range(-3, 5), size):
            if gcd(*support) != 1:
                continue
            exponents = tuple((x,) for x in support)
            assert direct_weights(exponents, 2) == minimum_weights(exponents, 2)
            checked += 1
    for exponents, degree in (
        (((1, 0), (0, 1), (1, 1)), 2),
        (((1, 0), (0, 1), (2, 1)), 2),
        (((1, 0), (0, 1), (2, 1)), 1),
        (((1, 0), (0, -1), (1, -1)), 2),
    ):
        assert direct_weights(exponents, degree) == minimum_weights(exponents, degree)
    print(f"{checked} rank-one supports and four rank-two cases match an independent basis-assignment oracle")


def evaluate(decoder, state):
    return sum(coefficient * prod(x ** u for x, u in zip(state, powers))
               for powers, coefficient in decoder.items())


def replay(result, base, seed=None):
    coefficients = {alpha: (-1) ** i * (i + 1) for i, alpha in enumerate(result.support)}
    seed = seed if seed is not None else (1,) * len(base)
    diagonal, decoders = one_instruction(result, coefficients, base, seed)
    m = result.decoder_count
    assert len(decoders) == m
    for j in range(m, 4 * m + 2):
        t = j % m
        k = j // m
        state = tuple(a ** (-k) for a in diagonal)
        previous = tuple(a ** (-(k - 1)) for a in diagonal)
        assert tuple(a * x for a, x in zip(diagonal, state)) == previous
        expected = sum(
            c * prod((Fraction(s) * Fraction(e) ** j) ** a for s, e, a in zip(seed, base, alpha))
            for alpha, c in coefficients.items()
        )
        assert evaluate(decoders[t], state) == expected


def verify_smith(result, base):
    valuations = prime_valuations(base)
    for case in result.cases:
        if case.rows is not None:
            assert case.order == order_by_smith(case.rows, result.support, valuations)


def arithmetic_progression_family():
    for degree in range(1, 9):
        gap = 10**6 + 3 if degree == 2 else degree ** 2 + 1
        support = tuple((1 + j * gap,) for j in range(degree + 1))
        result = test_decoders(support, degree, (2,))
        weights = ((Fraction(1, degree),), (gap + Fraction(1, degree),))
        assert result.width == 2 and len(result.cases) == 1
        assert result.cases[0].weights == weights
        assert result.cases[0].rows == tuple((degree - j, j) for j in range(degree + 1))
        assert result.decoder_count == degree
        verify_smith(result, (2,))
        if degree != 2:
            replay(result, (2,), (Fraction(3, 5),))
        else:
            # Check the actual large exponents at j=2, using exact integers.
            diagonal, decoders = one_instruction(result, dict.fromkeys(support, 1), (2,))
            state = tuple(a ** -1 for a in diagonal)
            assert evaluate(decoders[0], state) == sum(2 ** (2 * a) for a, in support)
            assert tuple(a * x for a, x in zip(diagonal, state)) == (1, 1)
    print("the arithmetic-progression family has width two and decoder costs 1 through 8")
    print("b=2, M=1000003: unique weights 1/2 and 2000007/2; decoder cost 2")

    support = tuple((1 + 40 * j,) for j in range(7))
    result = test_decoders(support, 6, (Fraction(8, 27),))
    verify_smith(result, (Fraction(8, 27),))
    assert result.decoder_count == 2
    replay(result, (Fraction(8, 27),))
    print("at b=6, base 8/27 has two decoders instead of six")


def compare_weights_and_collisions():
    exponents = ((1,), (2,), (5,))
    result = test_decoders(exponents, 2, (2,))
    assert result.all_injective and result.decoder_count == 1
    assert [(case.weights[1][0], case.order) for case in result.cases] == [
        (Fraction(5, 2), 2), (4, 1), (5, 1)
    ]
    width, ordered = minimum_weights(exponents, 2, ordered=True)
    assert width == result.width and len(ordered) == 2 * len(result.cases)
    verify_smith(result, (2,))
    replay(result, (2,))
    print("I={1,2,5}: minimum-width tuples have orders 2, 1, 1, so one decoder suffices")

    collision = test_decoders(((0,), (1,), (-1,)), 2, (2,))
    assert collision.width == 2 and collision.decoder_count is None
    for case in collision.cases:
        if case.collision:
            assert any(set(case.collision) <= set(fiber)
                       for fiber in monomial_fibers(case.weights, 2).values())
    assert any(case.order == 1 for case in collision.cases)
    print("I={-1,0,1}: both injective and colliding tuples occur at minimum width")


def multivariate():
    exponents = ((1, 0), (0, 1))
    base = (Fraction(8, 9), Fraction(27, 10))
    result = test_decoders(exponents, 2, base)
    assert result.width == 2 and result.all_injective and result.decoder_count == 1
    assert {case.order for case in result.cases} == {1, 2}
    verify_smith(result, base)
    replay(result, base, (Fraction(2, 7), Fraction(5, 11)))
    print("rank two: exact multivariate records and agreement with the Smith test")

    for d, degree, primes in ((2, 5, (2, 3)), (3, 3, (2, 3, 5))):
        layered = tuple((1,) + v for v in product(range(degree + 1), repeat=d - 1)
                        if sum(v) <= degree)
        result = test_decoders(layered, degree, primes)
        assert result.width == d and len(result.cases) == 1
        assert result.decoder_count == degree
        verify_smith(result, primes)
        replay(result, primes)
    print("at character rank: two registers need five decoders and three need three")

    for bad_exponents, bad_base in (
        (((2,), (4,)), (2,)),
        (exponents, (2, 4)),
        (exponents, (-2, 3)),
    ):
        try:
            test_decoders(bad_exponents, 2, bad_base)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a wrong lattice, nondense base, or negative base")


if __name__ == "__main__":
    independent_sets()
    arithmetic_progression_family()
    compare_weights_and_collisions()
    multivariate()

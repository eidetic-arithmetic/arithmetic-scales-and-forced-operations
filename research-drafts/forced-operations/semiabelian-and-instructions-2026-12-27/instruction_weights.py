"""Minimum polynomial register weights and the injective-chart decoder count."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, lcm, prod

from sympy import Matrix, ZZ, factorint
from sympy.matrices.normalforms import smith_normal_form


@cache
def simplex(width, degree):
    """Nonnegative exponent tuples of total degree at most degree."""
    if width == 0:
        return ((),)
    return tuple((i,) + rest for i in range(degree + 1)
                 for rest in simplex(width - 1, degree - i))


def _support(exponents):
    rows = tuple(sorted(set(map(tuple, exponents))))
    if not rows or not rows[0]:
        raise ValueError("expected a support in a positive-rank character lattice")
    d = len(rows[0])
    if any(len(row) != d or any(type(x) is not int for x in row) for row in rows):
        raise ValueError("support must have consistent integer exponents")
    smith = smith_normal_form(Matrix(rows), domain=ZZ)
    if len(rows) < d or any(abs(smith[i, i]) != 1 for i in range(d)):
        raise ValueError("the support must generate the supplied Z^d")
    return rows


def _extend(flat, monomial, exponent):
    """Add a vector-valued equation to reduced row echelon form."""
    width = len(monomial)
    row = tuple(map(Fraction, monomial + exponent))
    for pivot, old in flat:
        if row[pivot]:
            row = tuple(a - row[pivot] * b for a, b in zip(row, old))
    pivot = next((i for i in range(width) if row[i]), None)
    if pivot is None:
        return None if any(row[width:]) else flat
    row = tuple(a / row[pivot] for a in row)
    others = tuple(
        (j, tuple(a - old[pivot] * b for a, b in zip(old, row)) if old[pivot] else old)
        for j, old in flat
    )
    return tuple(sorted(others + ((pivot, row),)))


def _scaled_columns(weights):
    scale = lcm(*(x.denominator for row in weights for x in row))
    columns = tuple(zip(*(tuple(int(scale * x) for x in row) for row in weights)))
    return scale, columns


def _image(monomial, columns):
    return tuple(sum(x * y for x, y in zip(monomial, column)) for column in columns)


def _covers(weights, support, monomials):
    scale, columns = _scaled_columns(weights)
    missing = {tuple(scale * x for x in row) for row in support}
    for monomial in monomials:
        missing.discard(_image(monomial, columns))
        if not missing:
            return True
    return False


def monomial_fibers(weights, degree):
    """Return every degree-simplex fiber of a rational weight tuple."""
    weights = tuple(tuple(map(Fraction, row)) for row in weights)
    scale, columns = _scaled_columns(weights)
    fibers = {}
    for monomial in simplex(len(weights), degree):
        key = tuple(Fraction(x, scale) for x in _image(monomial, columns))
        fibers.setdefault(key, []).append(monomial)
    return {alpha: tuple(monomials) for alpha, monomials in fibers.items()}


def _minimum_at_width(support, width, degree):
    monomials = simplex(width, degree)
    nonconstant = monomials[1:]
    visited = set()
    feasible = set()
    examined = set()

    def visit(index, flat, tied):
        if len(flat) == width:
            weights = tuple(sorted(row[width:] for _, row in flat))
            if weights not in examined:
                examined.add(weights)
                if _covers(weights, support, monomials):
                    feasible.add(weights)
            return
        if len(flat) + len(support) - index < width:
            return
        state = index, flat, tied
        if state in visited:
            return
        visited.add(state)
        for monomial in nonconstant:
            # Lexicographically order the columns of the assigned rows.
            if any(monomial[i] > monomial[i + 1] for i in tied):
                continue
            updated = _extend(flat, monomial, support[index])
            if updated is not None:
                visit(index + 1, updated, tuple(i for i in tied if monomial[i] == monomial[i + 1]))

    visit(0, (), tuple(range(width - 1)))
    return tuple(sorted(feasible))


def minimum_weights(exponents, degree, *, ordered=False):
    """Return the width and all minimum tuples, modulo coordinate permutation by default."""
    if type(degree) is not int or degree < 1:
        raise ValueError("degree must be a positive integer")
    support = _support(exponents)
    nonzero = tuple(row for row in support if any(row))
    for width in range(len(support[0]), len(nonzero) + 1):
        if comb(width + degree, degree) - 1 < len(nonzero):
            continue
        tuples = _minimum_at_width(nonzero, width, degree)
        if tuples:
            if ordered:
                tuples = tuple(sorted({row for tup in tuples for row in permutations(tup)}))
            return width, tuples
    raise AssertionError("one register per nonzero support exponent always works")


def prime_valuations(base):
    """Columns v_p(e) for a tuple of positive rational coordinates."""
    base = tuple(map(Fraction, base))
    if any(x <= 0 for x in base):
        raise ValueError("base coordinates must be positive")
    valuations = {}
    for i, x in enumerate(base):
        for factor, sign in ((x.numerator, 1), (x.denominator, -1)):
            for p, value in factorint(factor).items():
                valuations.setdefault(int(p), [0] * len(base))[i] += sign * int(value)
    return {p: tuple(row) for p, row in valuations.items()}


def _dots(row, valuations):
    return sum(x * y for x, y in zip(row, valuations))


def order_by_weights(weights, valuations):
    """Order of e^I in the monomial quotient when selected rows have full rank."""
    return lcm(*(_dots(row, v).denominator for v in valuations.values() for row in weights))


def order_by_smith(rows, support, valuations):
    """Independent lattice-index calculation using Smith normal forms."""
    matrix = Matrix(rows)
    rank = matrix.cols
    if matrix.rows < rank:
        raise ValueError("selected degree rows must have full column rank")
    smith = smith_normal_form(matrix, domain=ZZ)
    index = prod(abs(smith[i, i]) for i in range(rank))
    if index == 0:
        raise ValueError("selected degree rows must have full column rank")
    orders = []
    for v in valuations.values():
        target = Matrix([_dots(row, v) for row in support])
        extended = smith_normal_form(matrix.row_join(target), domain=ZZ)
        if matrix.rows > rank and extended[rank, rank]:
            raise ValueError("target valuations must lie in the rational column span")
        larger_index = prod(abs(extended[i, i]) for i in range(rank))
        if not larger_index or index % larger_index:
            raise ValueError("target valuations must lie in the rational column span")
        orders.append(int(index // larger_index))
    return lcm(*orders)


@dataclass(frozen=True)
class WeightCase:
    weights: tuple
    collision: tuple | None
    rows: tuple | None
    order: int | None


@dataclass(frozen=True)
class DecoderTest:
    support: tuple
    degree: int
    width: int
    cases: tuple

    @property
    def all_injective(self):
        return all(case.collision is None for case in self.cases)

    @property
    def decoder_count(self):
        """None means the injective-chart count does not apply."""
        return min(case.order for case in self.cases) if self.all_injective else None


def test_decoders(exponents, degree, base):
    support = _support(exponents)
    base = tuple(base)
    if len(base) != len(support[0]):
        raise ValueError("base and support ranks differ")
    valuations = prime_valuations(base)
    if not valuations or Matrix(tuple(valuations.values())).rank() != len(base):
        raise ValueError("the base must generate a dense cyclic subgroup")
    width, tuples = minimum_weights(support, degree)
    cases = []
    for weights in tuples:
        fibers = monomial_fibers(weights, degree)
        pair = next((fiber[:2] for fiber in fibers.values() if len(fiber) > 1), None)
        if pair is not None:
            cases.append(WeightCase(weights, pair, None, None))
        else:
            rows = tuple(fibers[alpha][0] for alpha in support)
            order = order_by_weights(weights, valuations)
            cases.append(WeightCase(weights, None, rows, order))
    return DecoderTest(support, degree, width, tuple(cases))


def one_instruction(test, coefficients, base, seed=None):
    """Return the diagonal backward factors and a decoder per record residue.

    Scalar Laurent coefficients are indexed by the same support as the test.
    On index j = t + m*k, the registers are the inverse diagonal factors
    raised to k and decoder t reads the prescribed value at seed*base**j.
    """
    if not test.all_injective:
        raise ValueError("the exact cost test requires injective minimum tuples")
    if set(coefficients) != set(test.support) or any(x == 0 for x in coefficients.values()):
        raise ValueError("the Laurent coefficients must have the tested support")
    base = tuple(base)
    valuations = prime_valuations(base)
    if len(base) != len(test.support[0]) or not valuations or Matrix(tuple(valuations.values())).rank() != len(base):
        raise ValueError("the base must generate a dense cyclic subgroup of the tested rank")
    seed = (1,) * len(test.support[0]) if seed is None else tuple(map(Fraction, seed))
    if len(seed) != len(test.support[0]) or any(x == 0 for x in seed):
        raise ValueError("expected a torus seed of the tested dimension")
    case = min(test.cases, key=lambda c: order_by_weights(c.weights, valuations))
    modulus = order_by_weights(case.weights, valuations)
    diagonal = tuple(
        prod(Fraction(p) ** int(-modulus * _dots(row, v)) for p, v in valuations.items())
        for row in case.weights
    )
    decoders = tuple(
        {
            powers: Fraction(coefficients[alpha]) * prod(
                (s * Fraction(x) ** t) ** a for s, x, a in zip(seed, base, alpha)
            )
            for alpha, powers in zip(test.support, case.rows)
        }
        for t in range(modulus)
    )
    return diagonal, decoders

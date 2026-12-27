"""Independent exact replay for the finite character-price test."""

from fractions import Fraction
from itertools import product

import sympy as sp

from orbit_price import PriceProblem


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def rejected(operation, description):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError(description)


def add_term(result, exponent, coefficient):
    value = sp.expand(result.get(exponent, 0) + coefficient)
    if value:
        result[exponent] = value
    else:
        result.pop(exponent, None)


def multiply(left, right):
    result = {}
    for (a, c), (b, d) in product(left.items(), right.items()):
        add_term(result, tuple(i + j for i, j in zip(a, b)), c * d)
    return result


def substitute(decoder, characters, rank):
    result = {}
    for powers, coefficient in decoder.items():
        exponent = tuple(sum(powers[i] * a[j] for i, a in enumerate(characters)) for j in range(rank))
        add_term(result, exponent, coefficient)
    return result


def verify(witness, numerators, denominator, dimension, degree, *, polynomial=False, generators=()):
    require(witness is not None and witness.dimension == dimension, "expected register dimension")
    require(len(witness.numerators) == len(numerators), "expected number of outputs")
    rank = len(next(iter(denominator)))
    for generator in generators:
        moved = [tuple(sum(c * v for c, v in zip(row, a)) for row in generator) for a in witness.characters]
        require(sorted(moved) == sorted(witness.characters), "Galois-stable multiset with multiplicity")
    for polynomial_in_registers in (witness.denominator, *witness.numerators):
        require(all(len(powers) == dimension and all(a >= 0 for a in powers) and sum(powers) <= degree
                    for powers in polynomial_in_registers), "degree in the actual decoder registers")
    common = substitute(witness.denominator, witness.characters, rank)
    require(bool(common), "common denominator is nonzero after substitution")
    if polynomial:
        require(witness.denominator == {(0,) * dimension: 1}, "polynomial denominator is one")
    for reading, decoder in zip(numerators, witness.numerators):
        evaluated = substitute(decoder, witness.characters, rank)
        require(multiply(evaluated, denominator) == multiply(common, reading), "independent Laurent identity")


def one_variable(values):
    return {(exponent,): coefficient for exponent, coefficient in values.items()}


def check_basic_prices():
    unit = {(0,): 1}
    symmetric = ({(-1,): 1, (1,): 1},)
    task = PriceProblem(symmetric)
    require(task.find(1, 1) is None and task.find(1, 5, polynomial=True) is None,
            "one linear rational register fails and polynomial powers remain one-sided")
    verify(task.minimum(2), symmetric, unit, 1, 2)
    verify(task.minimum(1, polynomial=True), symmetric, unit, 2, 1, polynomial=True)
    print("t+t^-1: rational dimension 1 at degree 2, polynomial dimension 2 at degree 1.")

    denominator = {(0,): 1, (1,): 1}
    reciprocal = PriceProblem((unit,), denominator)
    verify(reciprocal.minimum(1), (unit,), denominator, 1, 1)
    require(reciprocal.minimum(4, polynomial=True) is None, "a genuine Laurent pole rules out polynomial decoders")
    print("1/(1+t): rational dimension 1; every polynomial dimension is ruled out by the pole.")

    readings = ({(2,): 1}, {(3,): 1})
    powers = PriceProblem(readings)
    require(powers.find(1, 2) is None and powers.find(1, 2, polynomial=True) is None,
            "the powers cannot use the same single register at degree two")
    verify(powers.minimum(2), readings, unit, 2, 2)
    verify(powers.minimum(3, polynomial=True), readings, unit, 1, 3, polynomial=True)
    fractional = PriceProblem(({(1,): 1},)).test_characters(((Fraction(1, 2),),), 2, polynomial=True)
    verify(fractional, ({(1,): 1},), unit, 1, 2, polynomial=True)
    require(fractional.numerators == ({(2,): 1},), "half-character is squared by the polynomial decoder")
    print("(t^2,t^3): dimension 2 at degree 2 and dimension 1 at degree 3. A half-character also replays exactly.")


def check_cancellation_and_denominators():
    unit = {(0,): 1}
    geometric_sum = ({(i,): 1 for i in range(6)},)
    task = PriceProblem(geometric_sum)
    cancelled = task.minimum(1)
    verify(cancelled, geometric_sum, unit, 2, 1)
    require(task.find(1, 1) is None, "one register cannot realize the cancellation")
    explicit = task.test_characters(((1,), (6,)), 1)
    verify(explicit, geometric_sum, unit, 2, 1)
    require(substitute(explicit.denominator, explicit.characters, 1) == {(0,): 1, (1,): -1},
            "geometric series uses 1-t to cancel")
    verify(task.minimum(1, polynomial=True), geometric_sum, unit, 5, 1, polynomial=True)
    print("1+t+...+t^5: rational dimension 2 via (1-t^6)/(1-t); polynomial dimension 5 at degree 1.")

    plus = one_variable({0: 1, 1: 1})
    minus = one_variable({0: 1, 1: -1})
    common = multiply(plus, minus)
    verify(PriceProblem((unit,), plus).find(1, 1), (unit,), plus, 1, 1)
    verify(PriceProblem((unit,), minus).find(1, 1), (unit,), minus, 1, 1)
    both = PriceProblem((minus, plus), common)
    require(both.find(1, 1) is None, "separate denominators cannot fake a joint decoder")
    verify(both.minimum(1), (minus, plus), common, 2, 1)
    verify(both.minimum(2), (minus, plus), common, 1, 2)
    print("1/(1+t), 1/(1-t): individually dimension 1 at degree 1; jointly dimension 2 with a common denominator.")

    common_factor = {(0, 0): 1, (0, 1): 1}
    cancelled_numerator = multiply({(1, 0): 1}, common_factor)
    primitive = PriceProblem((cancelled_numerator,), common_factor)
    verify(primitive.minimum(1, polynomial=True), (cancelled_numerator,), common_factor, 1, 1, polynomial=True)
    require(primitive.test_characters(((1, 0), (0, 1)), 1) is None,
            "a character outside the observable rational span cannot pad a witness")
    print("A common factor cancels before the Laurent pole and lattice-rank tests.")


def check_galois_and_coefficients():
    unit = {(0,): 1}
    inversion = (((-1,),),)
    root = sp.sqrt(2)
    field = sp.QQ.algebraic_field(root)
    reading = ({(-1,): -root, (1,): root},)
    conjugate_reading = PriceProblem(reading, field=field, galois_generators=inversion)
    require(conjugate_reading.find(1, 4) is None, "no nonzero character in a one-slot Galois-stable multiset")
    verify(conjugate_reading.minimum(1), reading, unit, 2, 1, generators=inversion)
    verify(conjugate_reading.minimum(1, polynomial=True), reading, unit, 2, 1,
           polynomial=True, generators=inversion)
    require(conjugate_reading.test_characters(((-1,), (1,), (1,)), 1) is None, "multiplicities must descend as well")
    denominator = {(0,): 1, (1,): root}
    verify(PriceProblem((unit,), denominator, field=field).minimum(1), (unit,), denominator, 1, 1)
    print("Quadratic Galois inversion forces two slots; coefficients and decoder identities replay over Q(sqrt(2)).")

    rotation = (((0, -1), (1, -1)),)
    triangle = ({(1, 0): 1, (0, 1): 1, (-1, -1): 1},)
    orbit = PriceProblem(triangle, galois_generators=rotation)
    require(len(orbit.group) == 3 and orbit.find(2, 2) is None, "order-three action forces a full nonzero orbit")
    verify(orbit.minimum(1, polynomial=True), triangle, {(0, 0): 1}, 3, 1,
           polynomial=True, generators=rotation)
    print("An order-three lattice action forces a three-slot orbit in rank two.")


def check_rejections():
    unit = {(0,): 1}
    constant = PriceProblem(({(0,): 2}, unit))
    verify(constant.minimum(0), ({(0,): 2}, unit), unit, 0, 0)
    require(PriceProblem(({(1,): 1},)).minimum(0) is None, "degree-zero cannot recover a nonconstant reading")
    require(PriceProblem(({(1, 0): 1}, {(0, 1): 1})).find(1, 4) is None, "one character cannot span rank two")
    rejected(lambda: PriceProblem((unit,), {}), "zero input denominator")
    rejected(lambda: PriceProblem((unit,), galois_generators=(((2,),),)), "noninvertible lattice generator")
    rejected(lambda: PriceProblem(({(1, 0): 1},), galois_generators=(((1, 1), (0, 1)),)), "infinite lattice action")
    rejected(lambda: PriceProblem(({(1,): 0.1},)), "inexact coefficient")
    rejected(lambda: PriceProblem((unit,)).find(1, -1), "negative decoding degree")
    print("Zero-slot constants pass; nonconstant degree zero, insufficient rank, and five malformed inputs are rejected.")


def check_interpolation_and_pencil():
    exponents = (-1, 0, 1, 2)
    denominator = (0, 2, 1, 0)
    numerators = ((1, 0, 1, 0), (0, 1, 0, 1))
    offsets = (-3, -1, 2, 4, 7)
    hidden = sp.Rational(3, 2)
    rows = []
    for offset in offsets:
        root = sp.Integer(2)**offset
        base = root * hidden
        for numerator in numerators:
            q = sum(c * base**a for a, c in zip(exponents, denominator))
            p = sum(c * base**a for a, c in zip(exponents, numerator))
            rows.append([(c - p * d / q) * root**a for a, c, d in zip(exponents, numerator, denominator)])
    matrix = sp.Matrix(rows)
    basis = matrix.nullspace()
    require(matrix.rank() == 3 and len(basis) == 1, "offset pencil has a unique projective solution")
    normalized = basis[0] / basis[0][1]
    require(tuple(normalized) == tuple(hidden**a for a in exponents), "interpolation recovers all character values")
    print("Five arbitrary offsets give a rank-three interpolation pencil recovering four character values.")

    u = sp.Symbol("u", nonzero=True)
    roots = [sp.Integer(2)**offset for offset in offsets]
    # The ratios 1/(1+root*s) are explained by a row vector (1,s).
    # Substituting a common formal shift s -> s*u^3 preserves rank and denominator validity.
    shifted = sp.Matrix([[root * hidden * u**3, -root] for root in roots])
    require(shifted.rank() == 1 and shifted * sp.Matrix([1, hidden * u**3]) == sp.zeros(len(offsets), 1),
            "formal shifting retains the kernel of the hidden rational pencil")
    require(all(sp.Poly(1 + root * hidden * u**3, u).degree() == 3 for root in roots),
            "all substituted denominators remain nonzero as functions")
    print("A common formal shift preserves the rank-one hidden pencil and all denominator functions.")


def main():
    check_basic_prices()
    check_cancellation_and_denominators()
    check_galois_and_coefficients()
    check_rejections()
    check_interpolation_and_pencil()
    print("All finite character-price regressions passed.")


if __name__ == "__main__":
    main()

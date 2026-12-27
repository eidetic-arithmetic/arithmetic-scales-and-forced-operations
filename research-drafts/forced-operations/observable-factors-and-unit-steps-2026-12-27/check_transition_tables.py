"""Replay the finite sampling, field and ring examples from Observable Factors."""
from itertools import combinations, product
from math import comb

import sympy as sp

from transition_tables import (
    determines_parametrization,
    monomials,
    sampling_dimension,
    vanishing_equations,
)

x, t, y, u, a, b, z, w = sp.symbols("x t y u a b z w")
coords = (x, t, y, u)


def finite_table(rows, formulas, degree, dimension):
    equations = vanishing_equations(rows, coords, degree)
    assert sampling_dimension(equations, coords) == dimension
    assert determines_parametrization(rows, coords, formulas, degree)
    return sp.groebner(equations, *coords, domain=sp.QQ), len(equations)


# The two finite covers.  One hidden grid recovers every pair of shifts.
pairs = 0
for i, j in combinations(range(7), 2):
    rows = [((p+i)**2, q+i, (p+j)**2, q+j) for p in range(5) for q in range(3)]
    formulas = ((z+i)**2, w+i, (z+j)**2, w+j)
    ideal, nullity = finite_table(rows, formulas, 2, 2)
    d = j-i
    assert ideal.contains(u-t-d)
    assert ideal.contains((y-x-d*d)**2-4*d*d*x)
    assert nullity == 6
    pairs += 1
print("Two finite covers, exact paired shift tables", pairs, "nullity through degree two", nullity)

# Many points on one slice do not certify the same claims.
partial = [(p*p, 0, (p+1)**2, 1) for p in range(200)]
assert not determines_parametrization(partial, coords, (z*z, w, (z+1)**2, w+1), 2)
assert sampling_dimension(vanishing_equations(partial, coords, 2), coords) == 1
print("One slice rejected despite", len(partial), "distinct inputs")

# Two charts have a common output on an entire input plane only at
# an exceptional point of the slope reading.  Check the actual ideals.
equations = []
for c in (1, 2):
    grid = list(product(range(1, 4), repeat=3))
    rows = [(p, p*q, s, c*s*q) for p, q, s in grid]
    ideal, nullity = finite_table(rows, (z, z*w, a, c*a*w), 2, 3)
    assert ideal.contains(x*u-c*t*y) and nullity == 1
    equations.append(x*u-c*t*y)
    assert all(eq.subs({y: 0, u: 0}) == 0 for eq in equations)
shared = sp.groebner(equations, y, u, domain=sp.QQ.frac_field(x, t))
assert shared.contains(y) and shared.contains(u)
print("Slope charts, shared generic output forced to the origin")

# A genuinely rational image and all denominator checks.
rows = [(sp.Rational(1, p+i), q+i, sp.Rational(1, p+j), q+j)
        for p, q in product(range(1, 7), range(4)) for i, j in [(1, 4)]]
ideal, _ = finite_table(rows, (1/(z+1), w+1, 1/(z+4), w+4), 2, 2)
assert ideal.contains((1+3*x)*y-x)
assert ideal.contains(u-t-3)
print("Paired reciprocal readings recovered with", len(rows), "samples")

# An interval of variables remains after every mixed forward/reverse
# elimination in the sharpness example. Compare every reachable interval.
total = 0
for n in range(1, 42):
    todo = {frozenset(range(n))}
    for depth in range(n):
        new = set()
        for interval in todo:
            assert len(interval) == n-depth
            for step in (-1, 1):
                reduced = frozenset(i for i in interval if i+step in interval)
                assert len(reduced) == len(interval)-1
                new.add(reduced)
                total += 1
        todo = new
    assert todo == {frozenset()}
print("Strict transcendence degree drops in both orientations", total)

# The coefficient of y after shifting detects a polynomial in n of
# degree <= d-1, tested at d distinct values. Verify the codimension.
for d in range(1, 13):
    basis = monomials((x, y), d)
    matrix = sp.Matrix([[m.diff(y).subs({x: 0, y: n}) for m in basis]
                        for n in range(d)])
    assert matrix.rank() == d
    assert len(basis) - d == 1 + comb(d+1, 2)
    assert sum(1 for m in basis if m.as_powers_dict()[x] == 1) == d
print("Stable polynomial ring, independent classes modulo the square through degree", d)

assert sampling_dimension([], (x, y)) == 2
assert sampling_dimension([1], (x, y)) == -1
for bad in ([], [(1, 2, 3)], [(1, 2.0)], [(a, 2)]):
    try:
        vanishing_equations(bad, (x, y), 2)
    except ValueError:
        pass
    else:
        raise AssertionError("malformed data accepted")
print("All finite sampling checks passed")

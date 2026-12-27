"""Replay the formulas as rational identities and compare with finite brute force."""
from itertools import combinations, product
from math import gcd

import sympy as sp

from formula_price import FormulaProblem, PriceProblem, _InputSpace, _integer_flat
from orbit_price import _extend


def product_power(point, a):
    assert len(point) == len(a)
    return sp.prod(x**i for x, i in zip(point, a))


def apply(polynomial, point, coefficient=lambda x: x):
    return sum(coefficient(c)*product_power(point, a) for a, c in polynomial.items())


def rational(formula, point, polynomial):
    if polynomial:
        assert formula.denominator == {(0,)*len(point): 1}
    for poly in (formula.denominator, *formula.numerators):
        assert all(len(m) == len(point) and all(int(e) == e >= 0 for e in m) for m in poly)
    common = sp.cancel(apply(formula.denominator, point))
    assert common != 0
    return tuple(sp.cancel(apply(f, point) / common) for f in formula.numerators)


def replay(p, b, r, a=None, poly_in=False, poly_out=False):
    witness = p.minimum(b, encoder_degree=a, polynomial_encoder=poly_in, polynomial_decoder=poly_out)
    if r is None:
        assert witness is None, (r, witness)
        return
    assert witness.dimension == r, (r, witness)
    assert witness.decoder.degree <= b and (a is None or witness.encoder.degree <= a)
    assert all(any(h) and all(isinstance(e, int) for e in h) for h in witness.characters)
    assert len(set(witness.characters)) == r
    for g in p.lattice.generators:
        assert {tuple(sp.Matrix(g)*sp.Matrix(h)) for h in witness.characters} == set(witness.characters)
    # Evaluate at the original ambient variables, independently of the search basis.
    ambient = p.lattice.problem
    s = sp.symbols(f"s0:{ambient.rank}")
    change = ambient.field.to_sympy
    denominator = apply(ambient.denominator, s, change)
    observed = tuple(sp.cancel(apply(f, s, change)/denominator) for f in ambient.numerators)
    encoded = rational(witness.encoder, observed, poly_in)
    coordinates = tuple(product_power(s, h) for h in p.lattice.basis)
    assert len(encoded) == r
    assert all(sp.cancel(x-product_power(coordinates, h)) == 0 for x, h in zip(encoded, witness.characters))
    result = rational(witness.decoder, encoded, poly_out)
    assert len(result) == len(observed) and all(sp.cancel(x-y) == 0 for x, y in zip(observed, result))
    return witness


def sums(weights, degree):
    values = {0}
    for _ in range(degree):
        values |= {a+b for a in weights for b in values}
    return values


def brute(weights, a, b, poly_in, poly_out):
    # With monomial inputs, any one term of a common denominator works.
    U = sums(weights, a)
    for r in range(1, len(weights)+1):
        for shift in ({0} if poly_in else U):
            for slots in combinations({u-shift for u in U if u != shift}, r):
                V = sums(slots, b)
                for q in ({0} if poly_out else V):
                    if all(x+q in V for x in weights):
                        return r
    return None


def compare():
    count = 0
    for weights in [(-1, 1), (-2, 1, 3), (2, 3), (2, 4, 6), (3, 5, 7), (1, 2, 4)]:
        p = FormulaProblem(PriceProblem([{(i,): 1} for i in weights]))
        assert p.birational
        assert abs(p.lattice.basis[0][0]) == gcd(*weights)
        for a, b, poly_in, poly_out in product((1, 2), (1, 2), (False, True), (False, True)):
            replay(p, b, brute(weights, a, b, poly_in, poly_out), a, poly_in, poly_out)
            count += 1
    print("Exact brute-force comparisons of bounded prices", count)


def examples():
    for observation in ([{(1,): 1, (-1,): 1}], [{(1, 0): 1, (0, 1): 1}],
                        [{(1,): 1, (2,): 1}], [{(1, 0): 1, (0, 1): 1}, {(1, 1): 1}]):
        p = FormulaProblem(PriceProblem(observation))
        assert not p.birational
        replay(p, 4, None)
        replay(p, 3, None, 2)
    pole = FormulaProblem(PriceProblem([{(0,): 1}], {(0,): 1, (1,): 1}))
    assert pole.birational
    replay(pole, 1, 1)
    replay(pole, 1, None, 5, True)
    replay(pole, 10, None, poly_out=True)
    p = FormulaProblem(PriceProblem([{(4, 4, -2): 1, (6, 6, -3): -1}],
                                   {(0, 0, 0): 1, (2, 2, -1): -1}))
    replay(p, 1, 1, 1, True, True)
    assert p.birational
    print("Generic fibres, poles, ambient lattices and removable factors passed")

    cusp = FormulaProblem(PriceProblem([{(2,): 1}, {(3,): 1}]))
    for poly_out in (False, True):
        replay(cusp, 3, 1, poly_out=poly_out)
        replay(cusp, 3, 2, poly_in=True, poly_out=poly_out)
        replay(cusp, 3, 1, 1, False, poly_out)
        replay(cusp, 3, 2, 2, True, poly_out)
    p = FormulaProblem(PriceProblem([{(3,): 1}, {(5,): 1}, {(7,): 1}]))
    replay(p, 2, 3, poly_out=True)
    replay(p, 2, 2)
    replay(p, 2, 2, poly_in=True)
    replay(p, 2, 3, poly_in=True, poly_out=True)
    p = FormulaProblem(PriceProblem([{(1,): 1}, {(2,): 1, (3,): 1}]))
    assert p.coefficient_rank == 3 and len(p.monomial_presentations) == 3
    for poly_in in (False, True):
        replay(p, 1, 3, poly_in=poly_in)
        replay(p, 2, 2, poly_in=poly_in, poly_out=True)
    print("Unbounded formulas, cusp gap, dependent columns and integral prices passed")


def families():
    p = FormulaProblem(PriceProblem([{(-1, 0): 1}, {(0, -1): 1}]))
    h = ((1, 0), (0, 1))
    V = _InputSpace(p.problem, 1)
    assert V.solve(h[:1], False) and V.solve(h[1:], False) and V.solve(h, False) is None
    assert _InputSpace(p.problem, 2).solve(h, False)
    p = FormulaProblem(PriceProblem([{(1, 0): 1}, {(1, 1): 1}, {(0, 1): 1, (0, -1): 1}]))
    assert p.birational and p.monomial_presentations is None
    replay(p, 4, None, poly_in=True, poly_out=True)
    # The registers z, zt, z/t can all be read polynomially with degree 2.
    V = _InputSpace(p.problem, 2)
    assert V.solve(((1, 0), (1, 1), (1, -1)), True)
    assert not V.solve(((0, 1),), True)
    replay(p, 2, 3, 2, True)
    print("Shared denominators and non-finitely generated character monoid passed")

    f = sp.QQ.algebraic_field(sp.sqrt(2))
    p = FormulaProblem(PriceProblem([{(1,): 1, (-1,): 1}, {(1,): sp.sqrt(2), (-1,): -sp.sqrt(2)}],
                                   field=f, galois_generators=[[[-1]]]))
    assert p.birational
    replay(p, 1, 2)
    replay(p, 1, 2, poly_in=True, poly_out=True)
    replay(p, 2, 2, 1, True)
    p = FormulaProblem(PriceProblem([{(1, 0): 1, (0, 1): 1}, {(1, 1): 1}],
                                   field=f, galois_generators=[[[0, 1], [1, 0]]]))
    assert not p.birational
    print("Integral Galois actions and algebraic coefficient arithmetic passed")


def flat_test():
    cases = 0
    for a, b, c in product(range(-3, 4), range(-3, 4), range(-4, 5)):
        if not (a or b):
            continue
        flat = _extend((), [(a, b, c)])
        param = _integer_flat(flat, 2, 1)
        assert (param is not None) == (c % gcd(a, b) == 0)
        if param is not None:
            rows, size = param
            assert size == 1
            (x, dx), (y, dy) = rows[0][0], rows[1][0]
            assert a*x+b*y == c and a*dx+b*dy == 0 and gcd(dx, dy) == 1
        cases += 1
    print("Smith divisibility and primitive kernel checks", cases)


if __name__ == "__main__":
    flat_test()
    examples()
    families()
    compare()
    print("All formula encoder checks passed.")

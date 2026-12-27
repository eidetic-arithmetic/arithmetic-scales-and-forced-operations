"""Exact replay of the finite elliptic-window constructions and certificates."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod

import sympy as sp

from elliptic_windows import (
    P, add, consecutive, fit_weights, homogeneous, interpolate_window, multiple, negate,
    on_curve, seven_x_ideal, shift_divisor, six_x_model, two_window_model,
    x_determinant, x_shift_matrix,
)


def replay(model, points, *, both):
    state = model.initial()
    for point in points:
        assert model.read(state) == point[:2 if both else 1]
        state = model.step(state)


def check_points_and_interpolation():
    twice = (Fraction(129, 100), Fraction(-383, 1000))
    assert add(P, P) == multiple(2) == twice
    assert add(P, negate(P)) is None and multiple(-2) == negate(twice)
    assert all(on_curve(p) for p in consecutive(1, 12))
    shapes = ((0, 0), (0, 3), (1, 0), (1, 1), (1, 4), (2, 1), (2, 2), (2, 3), (3, 2))
    total = 0
    for r, b in shapes:
        window = interpolate_window(r, b, first=2)
        n = comb(r + b, b)
        assert window.length == n and all(sum(a) <= b for a in window.monomials)
        nodes = tuple(prod(p**j for p, j in zip(window.primes, a)) for a in window.monomials)
        assert len(set(nodes)) == n
        determinant = sp.Matrix([[x**j for x in nodes] for j in range(n)]).det()
        assert determinant == prod(nodes[k] - nodes[j] for j, k in combinations(range(n), 2))
        replay(window, consecutive(2, n), both=True)
        total += n
    assert interpolate_window(2, 2, read_y=False).read((1, 1)) == (P[0],)
    print(f"Prime interpolation: {len(shapes)} register/degree pairs and {total} consecutive positions verified, including zero registers and degree zero")


def check_two_windows():
    p = consecutive(1, 7)
    x_model, x_d = two_window_model(p[:4], 2, read_y=False)
    replay(x_model, p[:4], both=False)
    recurrence, vectors = fit_weights(p[:4], x_d, 2, read_y=False)
    replay(recurrence.realize(vectors), p[:4], both=False)
    assert all(x_d) and recurrence == x_model.recurrence

    points = homogeneous(p[:6])
    assert all(sp.Matrix([points[i] for i in group]).det() for group in combinations(range(6), 3))
    assert two_window_model(p[:4], 2) is None

    both, weights = two_window_model(p[:5], 3)
    replay(both, p[:5], both=True)
    assert fit_weights(p[:5], weights, 3)[0] == both.recurrence
    # Independent projectivity determined by the first four correspondences.
    m = sp.Matrix(points[:3]).T
    n = sp.Matrix(points[1:4]).T
    alpha = m.inv() * sp.Matrix(points[3])
    beta = n.inv() * sp.Matrix(points[4])
    transform = n * sp.diag(*(b / a for a, b in zip(alpha, beta))) * m.inv()
    moved = transform * sp.Matrix(points[4])
    residual = moved.cross(sp.Matrix(points[5]))
    assert any(residual)

    modular = None
    for prime in sp.primerange(5, 1000):
        for j, value in enumerate(residual):
            if int(value.q) % prime and int(value.p) % prime:
                modular = prime, j, int(value.p) * pow(int(value.q), -1, prime) % prime
                break
        if modular is not None:
            break
    assert modular is not None
    larger, _ = two_window_model(p[:6], 4)
    replay(larger, p[:6], both=True)
    print("Projective recurrences: t=2 reads four x-values and at most two full points; t=3 reads five full points")
    print(f"Sixth full point: the forced t=3 projectivity has cross-product residual {modular[2]} in coordinate {modular[1]} modulo {modular[0]}; t=4 reads all six")


def check_det_divisor():
    for t in range(1, 11):
        for start in (1, 2, 8, -3 * t):
            divisor = shift_divisor(t, start, 3 * t - 1)
            assert len(divisor.zeros) == len(divisor.poles) == 2 * t
            assert not set(divisor.zeros) & set(divisor.poles)
            assert divisor.exhausted_abel_index == t * (2 * start + 3 * t - 2) != 0
        balanced = Fraction(2 - 3 * t, 2)
        assert (balanced.denominator == 1) == (t % 2 == 0)
        if balanced.denominator == 1:
            assert balanced <= 0 < balanced + 3 * t - 1
    x_model, _ = two_window_model(consecutive(1, 4), 2, read_y=False)
    assert [x_determinant(x_model, multiple(n)) for n in (1, 2, 3, -8)] == [0] * 4
    assert all(x_determinant(x_model, multiple(n)) for n in (-7, 4))

    d, x = x_model.outputs
    basis = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    shifted = tuple(x_model.step(e) for e in basis)
    near_zero = tuple(sum((x[j] - P[0] * d[j]) * e[j] for j in range(2)) for e in shifted)
    near_minus_p = tuple(sum(d[j] * e[j] for j in range(2)) for e in shifted)
    base = tuple(a - P[0] * b for a, b in zip(x, d))
    assert sp.Matrix((d, near_zero)).det() != 0 and sp.Matrix((base, near_minus_p)).det() != 0
    print("Shift divisor: Abel exhaustion rules out 3t-1 for positive windows; the sharp t=2 determinant has zeros P,2P,3P,-8P and both double poles")


def check_seven():
    points = consecutive(1, 7)
    model, weights = six_x_model(points[:6])
    replay(model, points[:6], both=False)
    assert all(weights)
    for start in (2, 4, -8):
        window = consecutive(start, 6)
        replay(six_x_model(window)[0], window, both=False)

    a, b, c, u = sp.symbols("a b c u")
    matrix, minors, ideal = seven_x_ideal(points)
    assert matrix.shape == (4, 3)
    assert sp.gcd_list([p.subs({a: 0, c: 1}) for p in minors]) == 1
    assert tuple(set(p.as_expr().free_symbols) for p in ideal.polys) == ({u, c}, {b, c}, {c})
    g = sp.Poly(ideal.polys[-1].as_expr(), c, domain=sp.QQ)
    assert g.degree() == 3
    primitive = g.clear_denoms()[1].primitive()[1]
    residues = [int(x) % 79 for x in primitive.all_coeffs()]
    inverse = pow(residues[0], -1, 79)
    assert tuple(inverse * x % 79 for x in residues) == (1, 67, 43, 52)
    assert all((v**3 + 67 * v**2 + 43 * v + 52) % 79 for v in range(79))
    assert not sp.polys.polytools.ground_roots(g) and g.count_roots(-sp.oo, sp.oo) == 3

    # Construct all initial weights in Q[c]/(g) by a nonzero row cross
    # product, then check every denominator and every homogeneous reading.
    b_at_c = b - ideal.polys[1].as_expr()

    def reduce(expression):
        return sp.Poly(expression, c, domain=sp.QQ).rem(g)

    narrowed = [[reduce(value.subs({a: 1, b: b_at_c})) for value in matrix[i, :]] for i in range(4)]
    assert reduce(c * (u - ideal.polys[0].as_expr()) - 1).is_zero
    initial = None
    for i, j in combinations(range(4), 2):
        candidate = [(narrowed[i][(k + 1) % 3] * narrowed[j][(k + 2) % 3]
                      - narrowed[i][(k + 2) % 3] * narrowed[j][(k + 1) % 3]).rem(g) for k in range(3)]
        if any(candidate):
            initial = candidate
            break
    assert initial is not None and all(initial)
    assert all(sum(a * d for a, d in zip(row, initial)).rem(g).is_zero for row in narrowed)
    weights = initial.copy()
    x_num = [reduce(d.as_expr() * p[0]) for d, p in zip(initial, points[:3])]
    for n in range(4):
        for series in (weights, x_num):
            series.append((reduce(c) * series[n] + reduce(b_at_c) * series[n + 1] + series[n + 2]).rem(g))
    assert all(weights)
    assert all((n - reduce(x[0]) * d).rem(g).is_zero for n, d, x in zip(x_num, weights, points))
    assert x_shift_matrix([p[0] for p in points], (c, b, a)) == matrix
    print("Seven x-values at t=3: six attained over Q; the seventh needs a cubic field, with three real embeddings")
    print("The normalized elimination cubic reduces to c^3+67c^2+43c+52 modulo 79; all seven cubic-field denominators are nonzero")


if __name__ == "__main__":
    check_points_and_interpolation()
    check_two_windows()
    check_det_divisor()
    check_seven()

"""Exact finite affine and projective windows on y^2 = x^3 - 2.

Fractions are used throughout. The point at infinity is represented
by None; it is excluded from affine readout windows.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt, prod

import sympy as sp


P = (Fraction(3), Fraction(5))


def on_curve(point):
    return point is None or point[1] ** 2 == point[0] ** 3 - 2


def negate(point):
    return None if point is None else (point[0], -point[1])


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = map(Fraction, a)
    u, v = map(Fraction, b)
    if x == u:
        if y == -v:
            return None
        slope = 3 * x * x / (2 * y)
    else:
        slope = (v - y) / (u - x)
    z = slope * slope - x - u
    return z, slope * (x - z) - y


def multiple(n, point=P):
    if type(n) is not int or not on_curve(point):
        raise ValueError("an integral multiple of a point on the curve is required")
    if n < 0:
        return multiple(-n, negate(point))
    answer = None
    while n:
        if n & 1:
            answer = add(answer, point)
        n //= 2
        if n:
            point = add(point, point)
    return answer


def consecutive(first, length, point=P):
    if type(length) is not int or length < 0:
        raise ValueError("window length must be a nonnegative integer")
    x = multiple(first, point)
    result = []
    for j in range(length):
        if x is None:
            raise ValueError("the affine window contains the point at infinity")
        result.append(x)
        if j + 1 < length:
            x = add(x, point)
    return tuple(result)


def prime_eigenvalues(registers):
    if type(registers) is not int or registers < 0:
        raise ValueError("the number of registers must be nonnegative")
    values = []
    candidate = 2
    while len(values) < registers:
        if all(candidate % prime for prime in values if prime <= isqrt(candidate)):
            values.append(candidate)
        candidate += 1
    return tuple(values)


def monomials(registers, degree):
    if type(registers) is not int or registers < 0 or type(degree) is not int or degree < 0:
        raise ValueError("nonnegative register count and degree required")
    if registers == 0:
        yield ()
        return
    for exponent in range(degree + 1):
        for suffix in monomials(registers - 1, degree - exponent):
            yield (exponent, *suffix)


def _linear_factor(poly, root):
    result = [Fraction(0)] * (len(poly) + 1)
    for j, coefficient in enumerate(poly):
        result[j] -= root * coefficient
        result[j + 1] += coefficient
    return result


def inverse_vandermonde_rows(nodes):
    """The j-th row consists of the coefficients of the j-th Lagrange polynomial."""
    nodes = tuple(map(Fraction, nodes))
    if len(set(nodes)) != len(nodes):
        raise ValueError("Vandermonde nodes must be distinct")
    for i, node in enumerate(nodes):
        poly = [Fraction(1)]
        denominator = Fraction(1)
        for j, other in enumerate(nodes):
            if j != i:
                poly = _linear_factor(poly, other)
                denominator *= node - other
        yield tuple(p / denominator for p in poly)


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@dataclass(frozen=True)
class PolynomialWindow:
    primes: tuple
    monomials: tuple
    coefficients: tuple
    degree: int

    @property
    def length(self):
        return len(self.monomials)

    def initial(self):
        return (Fraction(1),) * len(self.primes)

    def step(self, state):
        return tuple(prime * z for prime, z in zip(self.primes, state, strict=True))

    def read(self, state):
        if len(state) != len(self.primes):
            raise ValueError("wrong number of registers")
        states = tuple(map(Fraction, state))
        values = [prod(z**j for z, j in zip(states, powers)) for powers in self.monomials]
        return tuple(_dot(row, values) for row in self.coefficients)


def interpolate_window(registers, degree, *, first=1, point=P, read_y=True):
    """Read binomial(registers+degree, degree) consecutive affine points exactly."""
    names = tuple(monomials(registers, degree))
    primes = prime_eigenvalues(registers)
    nodes = tuple(prod(p**a for p, a in zip(primes, powers)) for powers in names)
    length = comb(registers + degree, degree)
    points = consecutive(first, length, point)
    rows = tuple(inverse_vandermonde_rows(nodes))
    coordinates = zip(*points)
    coefficients = tuple(tuple(_dot(row, coord) for row in rows)
                         for coord in tuple(coordinates)[:2 if read_y else 1])
    return PolynomialWindow(primes, names, coefficients, degree)


def homogeneous(points, read_y=True):
    return tuple((Fraction(1), *map(Fraction, point[:2 if read_y else 1])) for point in points)


def _rat(value):
    return Fraction(int(value.p), int(value.q))


@dataclass(frozen=True)
class Recurrence:
    """c[0]v_n + ... + c[t-1]v_(n+t-1) = v_(n+t)."""

    coefficients: tuple

    def __post_init__(self):
        if not self.coefficients:
            raise ValueError("a recurrence must have positive order")

    @property
    def order(self):
        return len(self.coefficients)

    def next(self, vectors):
        if len(vectors) != self.order:
            raise ValueError("provide one vector per recurrence coefficient")
        return tuple(_dot(self.coefficients, row) for row in zip(*vectors))

    def holds(self, vectors):
        return all(self.next(vectors[n:n + self.order]) == tuple(vectors[n + self.order])
                   for n in range(len(vectors) - self.order))

    def realize(self, vectors):
        """Put the first t readings on the Krylov basis e_0,...,e_(t-1)."""
        if not vectors or not self.holds(vectors):
            raise ValueError("vectors must satisfy the given recurrence")
        m = len(vectors[0])
        columns = tuple(tuple(v) for v in vectors[:self.order])
        columns += ((Fraction(0),) * m,) * (self.order - len(columns))
        return LinearWindow(self, tuple(tuple(row) for row in zip(*columns)))


@dataclass(frozen=True)
class LinearWindow:
    recurrence: Recurrence
    outputs: tuple

    def initial(self):
        return (Fraction(1),) + (Fraction(0),) * (self.recurrence.order - 1)

    def step(self, state):
        t = self.recurrence.order
        if len(state) != t:
            raise ValueError("wrong linear dimension")
        return tuple(self.recurrence.coefficients[i] * state[-1] + (state[i - 1] if i else 0)
                     for i in range(t))

    def read(self, state):
        u = tuple(_dot(row, state) for row in self.outputs)
        if not u[0]:
            raise ValueError("projective denominator vanishes")
        return tuple(x / u[0] for x in u[1:])


def fit_weights(points, weights, dimension, *, read_y=True):
    """Find an exact common recurrence for a prescribed nonzero scaling."""
    if type(dimension) is not int or dimension < 1:
        raise ValueError("positive linear dimension required")
    points = tuple(points)
    weights = tuple(map(Fraction, weights))
    if len(points) != len(weights) or not points or not all(weights):
        raise ValueError("each point needs a nonzero projective weight")
    vectors = tuple(tuple(d * x for x in p) for d, p in zip(weights, homogeneous(points, read_y)))
    rows, rhs = [], []
    for n in range(len(vectors) - dimension):
        for i in range(len(vectors[n])):
            rows.append([v[i] for v in vectors[n:n + dimension]])
            rhs.append(vectors[n + dimension][i])
    if not rows:
        return Recurrence((Fraction(0),) * dimension), vectors
    problem = sp.Matrix(rows), sp.Matrix(rhs)
    result = next(iter(sp.linsolve(problem)), None)
    if result is None:
        return None
    symbols = set().union(*(a.free_symbols for a in result))
    c = tuple(_rat(x.subs(dict.fromkeys(symbols, 0))) for x in result)
    return Recurrence(c), vectors


def _full_relation(window):
    """Find a dependence in which every position has a nonzero coefficient."""
    basis = sp.Matrix(window).T.nullspace()
    if not basis or any(not any(v[i] for v in basis) for i in range(len(window))):
        return None
    # Each coordinate is a nonzero polynomial in the search parameter.
    for n in range(len(window) * (len(basis) - 1) + 1):
        coefficients = sum((v * n**j for j, v in enumerate(basis)), sp.zeros(len(window), 1))
        if all(coefficients):
            return tuple(map(_rat, coefficients))
    raise AssertionError("the union of coordinate hyperplanes cannot cover the kernel")


def two_window_model(points, dimension, *, read_y=True):
    """Construct a dimension-t readout from two full relations on t+2 points."""
    points = tuple(points)
    if type(dimension) is not int or dimension < 1 or len(points) != dimension + 2:
        raise ValueError("two recurrence windows require exactly dimension+2 points")
    coords = homogeneous(points, read_y)
    left, right = _full_relation(coords[:-1]), _full_relation(coords[1:])
    if left is None or right is None:
        return None
    weights = [Fraction(1)]
    for a, b in zip(left, right):
        weights.append(weights[-1] * b / a)
    coefficients = tuple(-a / d / (left[-1] / weights[-2]) for a, d in zip(left[:-1], weights))
    recurrence = Recurrence(coefficients)
    vectors = tuple(tuple(d * x for x in p) for d, p in zip(weights, coords))
    if not recurrence.holds(vectors):
        raise AssertionError("the two projective relations did not synchronize")
    return recurrence.realize(vectors), tuple(weights)


def six_x_model(points):
    """A three-dimensional model for six distinct x values."""
    points = tuple(points)
    if len(points) != 6:
        raise ValueError("provide exactly six points")
    x = tuple(Fraction(p[0]) for p in points)
    if len(set(x)) != 6:
        raise ValueError("the six x coordinates must be distinct")
    alpha = (x[3] - x[2]) / (x[0] - x[3])
    beta = -(1 + alpha) * (x[3] - x[4]) / (x[1] - x[4])
    c = -(1 + alpha + beta) * (x[4] - x[5]) / (x[2] - x[5])
    recurrence = Recurrence((c, Fraction(0), Fraction(1)))
    weights = (alpha / c, beta / c, Fraction(1), 1 + alpha, 1 + alpha + beta, 1 + alpha + beta + c)
    vectors = tuple((d, d * value) for d, value in zip(weights, x))
    if not all(weights) or not recurrence.holds(vectors):
        raise AssertionError("the six-point formula did not give a projective recurrence")
    return recurrence.realize(vectors), weights


def x_shift_matrix(values, recurrence):
    """Rows on the t initial weights imposed by the scalar x readout.

    For n >= t, propagate the t formal initial coordinates and multiply
    the j-th coefficient by x_j - x_n. Coefficients may be symbolic.
    """
    values = tuple(values)
    t = len(recurrence)
    if t < 1:
        raise ValueError("a nonempty recurrence is required")
    states = [tuple(int(i == j) for i in range(t)) for j in range(t)]
    rows = []
    for n in range(t, len(values)):
        state = tuple(sum(recurrence[i] * states[n - t + i][j] for i in range(t)) for j in range(t))
        states.append(state)
        rows.append(tuple(state[j] * (values[j] - values[n]) for j in range(t)))
    return sp.Matrix(len(rows), t, [x for row in rows for x in row])


def seven_x_ideal(points):
    """Order-three shift matrix, divided minors and normalized lex basis."""
    points = tuple(points)
    if len(points) != 7:
        raise ValueError("this ideal uses exactly seven points")
    a, b, c, u = sp.symbols("a b c u")
    matrix = x_shift_matrix((p[0] for p in points), (c, b, a))
    minors = tuple(sp.cancel(matrix[list(rows), :].det() / c) for rows in combinations(range(4), 3))
    basis = sp.groebner((*[p.subs(a, 1) for p in minors], u * c - 1), u, b, c, order="lex", domain=sp.QQ)
    return matrix, minors, basis


@dataclass(frozen=True)
class ShiftDivisor:
    poles: tuple
    zeros: tuple
    remaining_degree: int
    exhausted_abel_index: int | None


def shift_divisor(dimension, start, length):
    """Indices of potential poles and prescribed zeros of the shift determinant."""
    if type(dimension) is not int or dimension < 1 or type(start) is not int or type(length) is not int or length < 0:
        raise ValueError("positive dimension and integral affine window required")
    if start <= 0 < start + length:
        raise ValueError("the affine window contains the point at infinity")
    poles = tuple(-j for j in range(dimension) for _ in range(2))
    zeros = tuple(range(start, start + max(0, length - dimension + 1)))
    remaining = len(poles) - len(zeros)
    return ShiftDivisor(poles, zeros, remaining, sum(zeros) - sum(poles) if remaining == 0 else None)


def x_determinant(model, point, shift=P):
    """Evaluate det of rows (X - x(Q+jP)D) A**j for the companion model."""
    if len(model.outputs) != 2:
        raise ValueError("the model must read exactly one affine coordinate")
    t = model.recurrence.order
    basis = tuple(tuple(Fraction(int(i == j)) for i in range(t)) for j in range(t))
    d, x = model.outputs
    rows = []
    for j in range(t):
        if point is None:
            raise ValueError("evaluation is at a potential pole")
        rows.append(tuple(_dot(x, e) - point[0] * _dot(d, e) for e in basis))
        if j + 1 < t:
            basis = tuple(model.step(e) for e in basis)
            point = add(point, shift)
    return _rat(sp.Rational(sp.Matrix(rows).det()))

"""Rank-boundary orbit decoders.  See Residue-Charts.tex.

Use a PriceProblem from orbit_price.py. Chart matrices have d rows and
act on *columns* written in the computed integral basis of the observable
lattice. A split schedule takes the d rational values of the step and the
initial point on that basis. No saturation in the ambient lattice is used.

The split schedule minimizes the number of decoders for one instruction.
For a birational observation it also minimizes over finite instruction
lists. With no birationality or instruction restriction, the full criterion
uses affine equivalence of rational maps (Section 5 of the paper).
"""

from dataclasses import dataclass
from itertools import combinations, product
from math import prod

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form


def dot(row, column):
    return sum(x*y for x, y in zip(row, column))


def evaluate(point, exponent):
    if len(point) != len(exponent):
        raise ValueError("point and exponent dimensions must agree")
    return prod(sp.sympify(t)**a for t, a in zip(point, exponent))


def rational_point(values, rank):
    values = tuple(sp.sympify(t) for t in values)
    if len(values) != rank or any(not t.is_Rational or not t for t in values):
        raise ValueError("use nonzero exact rational values on the observable basis")
    return values


def vector(column):
    if not all(x.is_Integer for x in column):
        raise ValueError("weight is outside the integral observable lattice")
    return tuple(map(int, column))


class ObservableLattice:
    """The actual lattice spanned by the support of a normalized tuple."""

    def __init__(self, problem):
        if not problem.support_rank:
            raise ValueError("the observation must be nonconstant")
        self.problem = problem
        self.rank = d = problem.support_rank
        basis = hermite_normal_form(sp.Matrix(problem.support).T)
        self.basis = tuple(vector(basis.col(i)) for i in range(d))
        pivots = basis.T.rref()[1]
        self.left = sp.zeros(d, problem.rank)
        inverse = basis.extract(pivots, range(d)).inv()
        for i, p in enumerate(pivots):
            self.left[:, p] = inverse[:, i]
        self.support = tuple(self.coordinates(a) for a in problem.support)
        self.generators = []
        for g in problem.generators:
            action = self.left * sp.Matrix(g) * basis
            self.generators.append(tuple(vector(action.row(i)) for i in range(d)))

    def coordinates(self, ambient):
        point = sp.Matrix(ambient)
        coords = self.left * point
        if sp.Matrix(self.basis).T * coords != point:
            raise ValueError("weight is outside the observable span")
        return vector(coords)

    def restrict(self, ambient_point):
        point = rational_point(ambient_point, self.problem.rank)
        return tuple(evaluate(point, a) for a in self.basis)

    def charts(self, degree, *, polynomial=False):
        """Yield one chart for each lattice embedding up to slot permutation."""
        if not isinstance(degree, int) or degree < 1:
            raise ValueError("the decoder budget must be a positive integer")
        problem = self.problem
        zero = (0,)*self.rank
        if polynomial:
            if problem.laurent is None:
                return
            exps = set().union(*problem.laurent)
            support = tuple(sorted({zero, *(self.coordinates(a) for a in exps)}))
        else:
            support = self.support
        pivots = sp.Matrix(support).T.rref()[1]
        inverse = sp.Matrix([support[i] for i in pivots]).inv()
        scale = sp.ilcm(1, *(v.q for v in inverse))
        integral = tuple(vector(row) for row in (scale*inverse).tolist())
        # The values of a row on d independent exponents determine it.
        pool = []
        interval = range(0 if polynomial else -degree, degree+1)
        for values in product(interval, repeat=self.rank):
            if not any(values):
                continue
            nums = tuple(dot(row, values) for row in integral)
            if any(n % scale for n in nums):
                continue
            row = tuple(n//scale for n in nums)
            image = tuple(dot(row, a) for a in support)
            shift = -min(image)
            if (not polynomial or shift == 0) and max(image)+shift <= degree:
                pool.append((row, shift, tuple(y+shift for y in image)))
        for selection in combinations(sorted(pool), self.rank):
            rows, shifts, cols = zip(*selection)
            if any(sum(entry) > degree for entry in zip(*cols)):
                continue
            index = abs(int(sp.Matrix(rows).det()))
            if not index:
                continue
            if any(any(tuple(dot(row, col) for col in zip(*g)) not in rows for row in rows)
                   for g in self.generators):
                continue
            yield Chart(rows, shifts, index)

    def formulas(self, chart, step, period, *, initial=None, polynomial=False):
        """Construct one affine-space decoder per residue in the split chart."""
        step = rational_point(step, self.rank)
        initial = rational_point((1,)*self.rank if initial is None else initial, self.rank)
        problem = self.problem
        if polynomial and problem.laurent is None:
            raise ValueError("a genuine pole forbids a polynomial decoder")
        parts = (({problem.zero: problem.field.one}, *problem.laurent)
                 if polynomial else (problem.denominator, *problem.numerators))
        terms = tuple(tuple((self.coordinates(a), problem.field.to_sympy(c))
                            for a, c in part.items()) for part in parts)
        for t in range(period):
            point = tuple(s*e**t for s, e in zip(initial, step))
            yield tuple({chart.image(a): c*evaluate(point, a) for a, c in part}
                        for part in terms)

    def split_schedule(self, degree, step, *, initial=None, polynomial=False):
        """Minimum decoder count with one instruction over a split Q-torus."""
        if any(sp.Matrix(g) != sp.eye(self.rank) for g in self.generators):
            raise ValueError("a nonsplit observable torus needs permutation-coordinate descent")
        if self.problem.field != sp.QQ:
            raise ValueError("the split schedule expects rational coefficients")
        step = rational_point(step, self.rank)
        best = None
        for chart in self.charts(degree, polynomial=polynomial):
            period, lift = chart.lift_period(step)
            if best is None or period < best[0]:
                best = period, lift, chart
                if period == 1:
                    break
        if best is None:
            return None
        period, lift, chart = best
        formulas = tuple(self.formulas(chart, step, period, initial=initial, polynomial=polynomial))
        return Schedule(chart, period, lift, formulas)


@dataclass(frozen=True)
class Chart:
    rows: tuple
    shift: tuple
    index: int

    def image(self, a):
        return tuple(dot(row, a)+s for row, s in zip(self.rows, self.shift))

    def lift_period(self, step):
        """Least positive j with split monomial lift, and a rational lift."""
        d = len(self.rows)
        step = rational_point(step, d)
        powers = tuple(zip(*self.rows))
        inverse = self.index*sp.Matrix(powers).inv()
        radicands = tuple(evaluate(tuple(map(abs, step)), vector(inverse.row(i)))
                          for i in range(d))
        positive = (1,)*d
        signs = tuple(1 if t > 0 else -1 for t in step)
        odd_lift = next((w for w in product((1, -1), repeat=d)
                         if all(evaluate(w, a) == s for a, s in zip(powers, signs))), None)
        # The order divides det J. Check absolute values and signs separately.
        for j in range(1, self.index+1):
            if self.index % j or (j % 2 and odd_lift is None):
                continue
            roots = []
            for r in radicands:
                n, den = (r**j).as_numer_denom()
                a, ok1 = sp.integer_nthroot(n, self.index)
                b, ok2 = sp.integer_nthroot(den, self.index)
                if not (ok1 and ok2):
                    break
                roots.append(sp.Rational(a, b))
            if len(roots) == d:
                lift = tuple(a*s for a, s in zip(roots, odd_lift if j % 2 else positive))
                assert all(evaluate(lift, a) == t**j for a, t in zip(powers, step))
                return j, lift
        raise AssertionError("the determinant must lift")


@dataclass(frozen=True)
class Schedule:
    chart: Chart
    period: int
    lift: tuple
    formulas: tuple

    def record(self, j):
        return tuple(t**(j//self.period) for t in self.lift)

    def previous(self, record):
        return tuple(a/t for a, t in zip(record, self.lift))

    def decode(self, j, record):
        den, *nums = self.formulas[j % self.period]

        def value(p):
            return sum(c*evaluate(record, a) for a, c in p.items())

        q = value(den)
        if q == 0:
            raise ZeroDivisionError("the chosen decoder has a pole at this index")
        return tuple(value(p)/q for p in nums)

"""Exact prices for formula encoders of rational torus observations.

Uses SymPy 1.14, z3-solver, orbit_price.py and rank_charts.py. The input may use
an ambient lattice. The answer's character columns are in the actual
observable lattice, with basis columns available as problem.lattice.basis.
Formulas on the input use the original ordered observation coordinates.
Output formulas use the character order in the witness. A nontrivial
Galois action requires the ordinary change to descended coordinates as
in the paper. This module returns formulas in split coordinates.

With a degree bound, minimum() decides both types of encoder and decoder.
It also decides unbounded rational encoders and the case of two polynomial
formulas. For unbounded polynomial encoding with rational decoding it
handles monomial observation rings. See Formula-Encoders.tex for the
existence test and the one-register bound in general.
"""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from itertools import combinations, product
from math import comb, lcm

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

from orbit_price import (
    PriceProblem, PriceWitness, _act, _difference, _extend, _generic_point,
    _powers, _register_table, _rows_for_collision, _translate,
)
from rank_charts import ObservableLattice


@dataclass(frozen=True)
class Formula:
    denominator: dict
    numerators: tuple

    @property
    def degree(self):
        return max(sum(a) for p in (self.denominator, *self.numerators) for a in p)


@dataclass(frozen=True)
class FormulaWitness:
    characters: tuple
    encoder: Formula
    decoder: Formula

    @property
    def dimension(self):
        return len(self.characters)


def _budget(value):
    if not isinstance(value, int) or value < 0:
        raise ValueError("degrees and register counts must be nonnegative integers")


def _integer_flat(flat, slots, rank):
    """Parametrize all integer points of an affine rational RREF flat."""
    n = slots * rank
    if not flat:
        offset, kernel = sp.zeros(n, 1), sp.eye(n)
    else:
        matrix = []
        for row in flat:
            denominator = lcm(*(Fraction(x).denominator for x in row))
            matrix.append([int(x*denominator) for x in row])
        augmented = sp.Matrix(matrix)
        base = DomainMatrix.from_Matrix(augmented[:, :n]).to_dense().convert_to(sp.ZZ)
        diagonal, left, right = (a.to_Matrix() for a in smith_normal_decomp(base))
        target = left*augmented[:, n]
        # The supplied RREF rows are independent.
        values = sp.zeros(n, 1)
        for i in range(len(flat)):
            divisor = diagonal[i, i]
            if target[i] % divisor:
                return None
            values[i] = target[i]//divisor
        offset = right * values
        kernel = right[:, len(flat):]
    linear = tuple(tuple(map(int, (offset[j], *kernel.row(j)))) for j in range(n))
    return tuple(linear[i*rank:(i+1)*rank] for i in range(slots)), kernel.cols


def _multiply(p, q, field):
    out = {}
    for (a, c), (b, f) in product(p.items(), q.items()):
        key = tuple(x+y for x, y in zip(a, b))
        out[key] = out.get(key, field.zero) + c*f
    return {a: c for a, c in out.items() if c}


class _InputSpace:
    """Pullbacks of all observation monomials of degree <= a over Q^a."""

    def __init__(self, problem, degree):
        self.problem = problem
        field = problem.field
        zero = (0,)*len(problem.numerators)
        layers = {zero: {problem.zero: field.one}}
        for _ in range(degree):
            new = {}
            for powers, poly in layers.items():
                new[powers] = _multiply(poly, problem.denominator, field)
            for powers, poly in layers.items():
                for j, numerator in enumerate(problem.numerators):
                    next_power = powers[:j]+(powers[j]+1,)+powers[j+1:]
                    if next_power not in new:
                        new[next_power] = _multiply(poly, numerator, field)
            layers = new
        self.support = set().union(*layers.values())
        powers = tuple(layers)
        assert powers[0] == zero
        # Retain independent columns so no nonzero coefficient vector
        # can specialize to the zero Laurent polynomial.
        matrix = DomainMatrix(
            [[layers[key].get(a, field.zero) for key in powers] for a in sorted(self.support)],
            (len(self.support), len(powers)), field,
        )
        pivots = matrix.rref()[1]
        self.powers = tuple(powers[i] for i in pivots)
        self.polynomials = tuple(layers[key] for key in self.powers)
        assert self.powers[0] == zero

    def solve(self, characters, polynomial):
        field = self.problem.field
        d = len(self.powers)
        rows = {}
        for i, character in enumerate(characters):
            for j, poly in enumerate(self.polynomials):
                for a, c in poly.items():
                    shifted = tuple(x+y for x, y in zip(a, character))
                    rows.setdefault((i, shifted), {})[j] = -c
                    rows.setdefault((i, a), {})[(i+1)*d+j] = c
        conditions = list(rows.values())
        if polynomial:
            conditions.extend({j: field.one} for j in range(1, d))
        matrix = DomainMatrix(dict(enumerate(conditions)), (len(conditions), (1+len(characters))*d), field)
        kernel = matrix.nullspace()
        if not kernel.shape[0]:
            return None
        row = kernel.to_list()[0]
        scale = next(c for c in row[:d] if c)
        blocks = tuple({p: field.to_sympy(field.quo(c, scale))
                        for p, c in zip(self.powers, row[i:i+d]) if c}
                       for i in range(0, len(row), d))
        return Formula(blocks[0], blocks[1:])

    def available(self, polynomial):
        supports = self.polynomials[0] if polynomial else self.support
        # For a polynomial encoder the denominator is fixed to Q^a,
        # so a single nonzero coefficient of that polynomial is enough.
        if polynomial:
            supports = (next(iter(supports)),)
        differences = {_difference(a, b) for a in self.support for b in supports}
        differences.discard(self.problem.zero)
        return tuple(v for v in sorted(differences) if self.solve((v,), polynomial))


class FormulaProblem:
    def __init__(self, problem):
        self.lattice = ObservableLattice(problem)

        def changed(poly):
            return {self.lattice.coordinates(a): problem.field.to_sympy(c) for a, c in poly.items()}

        self.problem = PriceProblem(
            tuple(changed(p) for p in problem.numerators), changed(problem.denominator),
            galois_generators=self.lattice.generators, field=problem.field,
        )

    @cached_property
    def birational(self):
        """Use the geometric generic fibre, including nontrivial finite fibres."""
        p = self.problem
        d = p.rank
        t = sp.symbols(f"t0:{d}")
        w = sp.symbols(f"w0:{d}")
        iv = sp.Symbol("iv")
        # Working over the rational function field of an AlgebraicField
        # can cause severe coefficient swell in SymPy's monic reduction.
        # Adjoin the primitive element by its defining equation instead.
        extra, relations = (), []
        if p.field.is_AlgebraicField:
            alpha = sp.Symbol("alpha")
            extra = (alpha,)
            field = sp.QQ.frac_field(*t)

            def expanded(values):
                return sp.Poly.from_list(values, alpha, domain=sp.QQ).as_expr()

            relations.append(expanded(p.field.mod.to_list()))

            def coefficient(c):
                return expanded(c.to_list())
        else:
            field = p.field.frac_field(*t)
            coefficient = p.field.to_sympy
        low = tuple(min(a[i] for a in p.support) for i in range(d))

        def evaluate(poly, point):
            return sum(coefficient(c)*sp.prod(y**(u-l) for y, u, l in zip(point, a, low))
                       for a, c in poly.items())

        q0, q1 = evaluate(p.denominator, t), evaluate(p.denominator, w)
        relations.extend(evaluate(f, w)*q0 - evaluate(f, t)*q1 for f in p.numerators)
        relations.append(iv*sp.prod(w)*q1-1)
        basis = sp.groebner(relations, iv, *w, *extra, order="grevlex", domain=field)
        # The geometric generic fibre in characteristic zero is reduced.
        return all(basis.reduce(a-b)[1] == 0 for a, b in zip(w, t))

    @cached_property
    def coefficient_rank(self):
        p = self.problem
        polys = (p.denominator, *p.numerators)
        rows = [[poly.get(a, p.field.zero) for a in p.support] for poly in polys]
        return DomainMatrix(rows, (len(rows), len(p.support)), p.field).rank()

    @cached_property
    def monomial_presentations(self):
        """Polynomials for all support monomials, or None if A is not monomial."""
        p = self.problem
        if p.laurent is None:
            return None
        t = sp.symbols(f"t0:{p.rank}")
        w = sp.symbols(f"w0:{p.rank}")
        y = sp.symbols(f"y0:{len(p.numerators)}")

        def monomial(a):
            return sp.prod(u**e if e >= 0 else v**(-e) for u, v, e in zip(t, w, a))

        relations = [u*v-1 for u, v in zip(t, w)]
        relations.extend(variable-sum(p.field.to_sympy(c)*monomial(a) for a, c in poly.items())
                         for variable, poly in zip(y, p.laurent))
        basis = sp.groebner(relations, *t, *w, *y, order="lex", domain=p.field)
        result = {}
        for a in sorted(set().union(*p.laurent)-{p.zero}):
            normal = basis.reduce(monomial(a))[1]
            if normal.has(*t, *w):
                return None
            result[a] = sp.Poly(normal, *y, domain=p.field)
        return result

    def _constrained_search(self, count, degree, polynomial, in_ring):
        """Exact linear integer test. Optionally require generators inside A."""
        import z3

        p = self.problem
        d = p.rank
        monomials = _powers(count, degree)
        if self.coefficient_rank > len(monomials):
            return None
        solver = z3.SolverFor("QF_LIA")
        slots = tuple(tuple(z3.Int(f"h_{i}_{j}") for j in range(d)) for i in range(count))
        if in_ring:
            generators = self.monomial_presentations
            coeffs = tuple(tuple(z3.Int(f"m_{i}_{j}") for j in range(len(generators)))
                           for i in range(count))
            for slot, row in zip(slots, coeffs):
                solver.add(*(c >= 0 for c in row))
                for j in range(d):
                    solver.add(slot[j] == sum(c*a[j] for c, a in zip(row, generators)))

        def same(left, right):
            return z3.And(*(x == y for x, y in zip(left, right)))

        def less(left, right):
            return z3.Or(*(z3.And(same(left[:j], right[:j]), left[j] < right[j]) for j in range(d)))

        for i, slot in enumerate(slots):
            solver.add(z3.Not(same(slot, p.zero)))
            if i:
                solver.add(less(slots[i-1], slot))
            for g in p.generators:
                moved = _act(g, slot)
                solver.add(z3.Or(*(same(moved, t) for t in slots)))
        table = tuple(tuple(sum(c*x[j] for c, x in zip(m, slots)) for j in range(d))
                      for m in monomials)

        def contains(a):
            return z3.Or(*(same(y, a) for y in table))

        if polynomial:
            for a in set().union(*p.laurent) - {p.zero}:
                solver.add(contains(a))
        elif self.coefficient_rank == len(p.support):
            # Every translate of every support monomial occurring in a
            # common multiplier must be present individually.
            anchor = tuple(z3.Int(f"anchor_{j}") for j in range(d))
            for a in p.support:
                solver.add(contains(tuple(x+b for x, b in zip(anchor, a))))
        while True:
            status = solver.check()
            if status == z3.unsat:
                return None
            if status != z3.sat:
                raise ArithmeticError(solver.reason_unknown())
            model = solver.model()

            def value(row):
                return tuple(model.eval(x, model_completion=True).as_long() for x in row)

            point = tuple(map(value, slots))
            answer = p.test_characters(point, degree, polynomial=polynomial)
            if answer:
                result = PriceWitness(point, answer.denominator, answer.numerators)
                if not in_ring:
                    return result, None
                numerators = []
                for row in coeffs:
                    poly = sp.prod(f**e for f, e in zip(generators.values(), value(row)))
                    numerators.append({tuple(m): c for m, c in poly.terms()})
                return result, Formula({(0,)*len(p.numerators): 1}, tuple(numerators))

            # For non-monomial coordinates a common multiplier may cancel
            # some support terms. Exclude just this failing equality pattern.
            assert not polynomial and self.coefficient_rank < len(p.support)
            shifted = [tuple(x+b for x, b in zip(y, a)) for y, a in product(table, p.support)]
            classes = {}
            changes = []
            for expression in shifted:
                key = value(expression)
                if key in classes:
                    changes.append(z3.Not(same(expression, classes[key])))
                else:
                    classes[key] = expression
            changes.extend(same(u, v) for u, v in combinations(classes.values(), 2))
            solver.add(z3.Or(*changes))

    def _integral_search(self, count, degree, polynomial):
        p = self.problem
        if count < p.rank or degree == 0 or (polynomial and p.laurent is None):
            return None
        monomials = _powers(count, degree)
        initial = p._equivariant_flats(count)
        if polynomial:
            required = set().union(*p.laurent) - {p.zero}
            if len(required) >= len(monomials):
                return None
            choices = {a: tuple(_rows_for_collision(m, a, p.rank) for m in monomials if any(m))
                       for a in sorted(required)}
        else:
            differences = {_difference(a, b) for a, b in product(p.support, repeat=2)}
            weights = {_difference(a, b) for a, b in combinations(monomials, 2)}
            collisions = sorted({_extend((), _rows_for_collision(w, a, p.rank))
                                 for w, a in product(weights, differences)})
        queue = deque(initial)
        seen = set(initial)
        while queue:
            flat = queue.popleft()
            params = _integer_flat(flat, count, p.rank)
            if params is None:
                continue
            characters, free = params
            table = _register_table(characters, monomials, p.rank, free)
            answer = p._decoder(table, count, polynomial)
            if answer is not None:
                shifted = {_translate(key, a) for key, a in product(table, p.support)}
                point = _generic_point(characters, shifted, free)
                assert all(c.denominator == 1 for a in point for c in a)
                return PriceWitness(tuple(tuple(map(int, a)) for a in point), *answer)
            if polynomial:
                branches = None
                for options in choices.values():
                    possible = {_extend(flat, equations) for equations in options}
                    possible.discard(None)
                    if flat in possible:
                        continue
                    if branches is None or len(possible) < len(branches):
                        branches = possible
                assert branches is not None
            else:
                branches = {_extend(flat, equations) for equations in collisions}
                branches.discard(None)
            queue.extend(sorted(branches - seen))
            seen.update(branches)
        return None

    def minimum(self, degree, *, encoder_degree=None, polynomial_encoder=False,
                polynomial_decoder=False):
        """Minimize the register count and return explicit formulas, or None.

        Without an encoder degree bound the polynomial-encoder and
        rational-decoder combination requires a monomial observation ring.
        """
        _budget(degree)
        if encoder_degree is not None:
            _budget(encoder_degree)
        p = self.problem
        if not degree or (polynomial_decoder and p.laurent is None):
            return None
        if encoder_degree is not None:
            space = _InputSpace(p, encoder_degree)
            available = space.available(polynomial_encoder)
            if len(available) < p.rank:
                return None
            for count in range(p.rank, len(available)+1):
                if self.coefficient_rank > comb(count+degree, count):
                    continue
                for characters in combinations(available, count):
                    if any(Counter(_act(g, a) for a in characters) != Counter(characters)
                           for g in p.generators):
                        continue
                    witness = p.test_characters(characters, degree, polynomial=polynomial_decoder)
                    if witness is None:
                        continue
                    encoder = space.solve(characters, polynomial_encoder)
                    if encoder is not None:
                        return FormulaWitness(characters, encoder,
                                              Formula(witness.denominator, witness.numerators))
            return None

        if not self.birational:
            return None
        if polynomial_encoder and self.monomial_presentations is None:
            if polynomial_decoder:
                return None
            raise NotImplementedError("supply an encoder bound for this nonmonomial ring")
        support = set().union(*p.laurent) if polynomial_encoder or polynomial_decoder else p.support
        upper = len({_act(g, a) for g in p.group for a in support} - {p.zero})
        for count in range(p.rank, upper+1):
            if self.coefficient_rank > comb(count+degree, count):
                continue
            if polynomial_encoder or not polynomial_decoder and self.coefficient_rank == len(p.support):
                found = self._constrained_search(count, degree, polynomial_decoder, polynomial_encoder)
                if found is None:
                    continue
                witness, encoder = found
                if encoder:
                    return FormulaWitness(witness.characters, encoder,
                                          Formula(witness.denominator, witness.numerators))
            else:
                witness = self._integral_search(count, degree, polynomial_decoder)
                if witness is None:
                    continue
            bound = 1
            while True:
                encoder = _InputSpace(p, bound).solve(witness.characters, False)
                if encoder is not None:
                    return FormulaWitness(witness.characters, encoder,
                                          Formula(witness.denominator, witness.numerators))
                bound += 1
        raise AssertionError("the complete support should always pass the integral test")

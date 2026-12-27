"""Field degrees for bounded polynomial or rational unit-step programs.

The input is a split PriceProblem in the rational observable character
space and a basis of the ground-field saturation lattice. The arithmetic
assumption is that the step values lift on that lattice, as in §29 of
One Instruction. Over positive rational split steps the basis can be
computed from the prime valuations. All calculations are exact.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm
from operator import index

from sympy import Matrix, eye, zeros, ZZ
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from instruction_weights import _extend as extend_vector, prime_valuations, simplex
from orbit_price import _affine_characters, _register_table, _rows_for_collision, _translate


def _rows(matrix):
    return tuple(tuple(map(Fraction, row)) for row in matrix.tolist())


def _integers(row):
    fractions = tuple(map(Fraction, row))
    denominator = lcm(*(value.denominator for value in fractions))
    return tuple(int(value * denominator) for value in fractions)


def _basis(lattice, rank):
    if lattice is None:
        return _rows(eye(rank))
    lattice = tuple(tuple(map(Fraction, row)) for row in lattice)
    if len(lattice) != rank or any(len(row) != rank for row in lattice):
        raise ValueError("supply a square basis of the ground-field saturation")
    matrix = Matrix(lattice)
    if not matrix.det() or any(entry.is_Integer is not True for entry in matrix.inv()):
        raise ValueError("the ground-field lattice must contain the character lattice")
    return lattice


def positive_rational_step_lattice(step):
    """Compute the saturation basis for independent positive rational steps."""
    step = tuple(step)
    if not step:
        return ()
    values = Matrix(tuple(prime_valuations(step).values()))
    if values.cols != len(step):
        raise ValueError("the step values must generate a dense orbit")
    basis = hermite_normal_form(values.T)
    if basis.cols != len(step):
        raise ValueError("the step values must generate a dense orbit")
    return _rows(basis.inv())


@dataclass(frozen=True)
class LatticeRequirement:
    basis: tuple
    index: int

    def contains(self, other):
        """Whether this basis lattice contains the other basis lattice."""
        if len(self.basis) != len(other.basis):
            raise ValueError("lattice ranks differ")
        if self.basis == other.basis:
            return True
        return all(value.is_Integer for value in Matrix(other.basis) * Matrix(self.basis).inv())


def _system(flat, costs, rank):
    """Clear the equations A diag(1/t) eta = B row by row."""
    if not flat:
        return zeros(0, len(costs)), zeros(0, rank)
    rows = [
        _integers(tuple(c / t for c, t in zip(row, costs)) + row[len(costs):])
        for _, row in flat
    ]
    augmented = Matrix(rows)
    return augmented[:, :len(costs)], augmented[:, len(costs):]


def _required(flat, costs, base):
    if not flat:
        return LatticeRequirement(base, 1)
    coefficients, targets = _system(flat, costs, len(base))
    # A column-lattice basis H of C gives C Gamma^l = H Gamma^m.
    fixed = hermite_normal_form(coefficients).inv() * targets
    ground = Matrix(base)
    relative = _rows(fixed * ground.inv())
    scale = lcm(*(value.denominator for row in relative for value in row))
    if scale == 1:
        return LatticeRequirement(base, 1)
    integral = Matrix([[int(scale * value) for value in row] for row in relative])
    columns = hermite_normal_form((scale * eye(len(base))).row_join(integral.T))
    lattice = columns.T * ground / scale
    lattice_index = scale ** len(base) / abs(columns.det())
    assert lattice_index.is_Integer
    return LatticeRequirement(_rows(lattice), int(lattice_index))


def required_lattice(coefficients, targets, costs, *, base_lattice=None):
    """Smallest lattice allowing A gamma = B with t_i gamma_i integral there.

    Rows of `targets` are character vectors. Return None for an inconsistent
    system. An empty system uses the supplied ground lattice as its rank.
    """
    coefficients = tuple(tuple(map(Fraction, row)) for row in coefficients)
    targets = tuple(tuple(map(Fraction, row)) for row in targets)
    costs = tuple(map(index, costs))
    base_lattice = None if base_lattice is None else tuple(base_lattice)
    rank = len(targets[0]) if targets else len(base_lattice or ())
    if len(coefficients) != len(targets) or any(len(row) != len(costs) for row in coefficients) or any(
        len(row) != rank for row in targets
    ) or any(t < 1 for t in costs):
        raise ValueError("inconsistent matrix sizes or nonpositive register costs")
    base = _basis(base_lattice, rank)
    flat = ()
    for row, target in zip(coefficients, targets):
        flat = extend_vector(flat, row, target)
        if flat is None:
            return None
    return _required(flat, costs, base)


@dataclass(frozen=True)
class SaturatedStepWitness:
    lattice: LatticeRequirement
    costs: tuple
    weights: tuple
    denominator: dict
    numerators: tuple


@dataclass(frozen=True)
class SaturatedStepAnalysis:
    width: int
    degree: int
    witnesses: tuple

    @property
    def field_degree_generators(self):
        """Successful degrees are exactly multiples of these generators."""
        generators = []
        for degree in sorted({witness.lattice.index for witness in self.witnesses}):
            if all(degree % previous for previous in generators):
                generators.append(degree)
        return tuple(generators)

    def witness_for_degree(self, degree):
        """Return a cover realizable over some extension of the stated degree."""
        degree = index(degree)
        if degree < 1:
            raise ValueError("field degree must be positive")
        return next((witness for witness in self.witnesses if degree % witness.lattice.index == 0), None)

    def witness_for_lattice(self, basis):
        """Return a witness whose required lattice is contained in this basis."""
        basis = tuple(basis)
        lattice = LatticeRequirement(_basis(basis, len(basis)), 1)
        return next((witness for witness in self.witnesses if lattice.contains(witness.lattice)), None)


def _profiles(total, least=1):
    if total == 0:
        yield ()
    for t in range(least, total + 1):
        for rest in _profiles(total - t, t):
            yield (t, *rest)


def _can_span(flat, slots, rank):
    # Each free weight can add one direction to the span of the fixed right sides.
    needed = rank - (slots - len(flat))
    if needed <= 0:
        return True
    span = ()
    for _, row in flat:
        span = extend_vector(span, row[slots:], ())
        if len(span) == needed:
            return True
    return False


def _witness_weights(flat, costs, lattice):
    if not flat:
        return ((Fraction(0),) * len(lattice.basis),) * len(costs)
    coefficients, targets = _system(flat, costs, len(lattice.basis))
    diagonal, left, right = smith_normal_decomp(coefficients, domain=ZZ)
    basis = Matrix(lattice.basis)
    transformed_targets = left * targets * basis.inv()
    values = zeros(len(costs), basis.rows)
    for j in range(targets.rows):
        values[j, :] = transformed_targets[j, :] / diagonal[j, j]
    assert all(value.is_Integer for value in values)
    integral_weights = _rows(right * values * basis)
    return tuple(tuple(x / t for x in row) for row, t in zip(integral_weights, costs))


class _Search:
    def __init__(self, problem, polynomial, degree, base):
        self.problem = problem
        self.polynomial = polynomial
        self.degree = degree
        self.base = base
        self.witnesses = []

    def _covered(self, lattice):
        return any(lattice.index % other.lattice.index == 0 and lattice.contains(other.lattice)
                   for other in self.witnesses)

    def _record(self, flat, costs, lattice):
        weights = _witness_weights(flat, costs, lattice)
        decoder = self.problem.test_characters(weights, self.degree, polynomial=self.polynomial)
        assert decoder is not None
        self.witnesses = [w for w in self.witnesses if not w.lattice.contains(lattice)]
        self.witnesses.append(SaturatedStepWitness(lattice, costs, weights, decoder.denominator, decoder.numerators))

    def _polynomial(self, costs):
        points = set().union(*self.problem.laurent) - {self.problem.zero}
        monomials = simplex(len(costs), self.degree)[1:]
        if len(monomials) < len(points):
            return
        stack = [()]
        visited = set()
        while stack:
            flat = stack.pop()
            if flat in visited:
                continue
            visited.add(flat)
            if not _can_span(flat, len(costs), len(self.base)):
                continue
            lattice = _required(flat, costs, self.base) if self.witnesses else None
            if lattice is not None and self._covered(lattice):
                continue
            branches = None
            for point in sorted(points):
                choices = {extend_vector(flat, u, point) for u in monomials}
                if flat in choices:
                    continue
                choices.discard(None)
                if branches is None or len(choices) < len(branches):
                    branches = choices
                if not choices:
                    break
            if branches is None:
                lattice = lattice or _required(flat, costs, self.base)
                self._record(flat, costs, lattice)
                if lattice.index == 1:
                    return
            else:
                stack.extend(sorted(branches - visited, reverse=True))

    def _rational(self, costs):
        p = self.problem
        slots, rank = len(costs), len(self.base)
        monomials = simplex(slots, self.degree)
        differences = sorted({tuple(b - a for a, b in zip(left, right))
                              for left, right in product(p.support, repeat=2)})

        @cache
        def data(flat):
            scalar = tuple(equation for _, row in flat
                           for equation in _rows_for_collision(row[:slots], row[slots:], rank))
            characters, free = _affine_characters(scalar, slots, rank)
            table = _register_table(characters, monomials, rank, free)
            return characters, free, table, _components(table, p.support)

        stack = [((), u) for u in reversed(monomials)]
        visited = set()
        while stack:
            flat, anchor = stack.pop()
            characters, free, table, components = data(flat)
            key = next(iter(_register_table(characters, (anchor,), rank, free)))
            part = components[key]
            state = flat, part[0]
            if state in visited:
                continue
            visited.add(state)
            lattice = _required(flat, costs, self.base) if self.witnesses else None
            if lattice is not None and self._covered(lattice):
                continue
            if p._decoder({k: table[k] for k in part}, slots, False) is not None:
                # Every part is in one coset. Its distinct formal weights
                # differ by fixed integral vectors, so none can coalesce.
                lattice = lattice or _required(flat, costs, self.base)
                self._record(flat, costs, lattice)
                if lattice.index == 1:
                    return
                continue
            if len(flat) == slots:
                continue

            # A passing descendant with denominator at the anchor must
            # introduce a collision incident to this component. Otherwise
            # its linear decoder equations would already pass on the flat.
            rows = {tuple(a - b for a, b in zip(table[key], u))
                    for key in part for other, u in table.items()
                    if any(a[1:] != b[1:] for a, b in zip(key, other))}
            branches = {extend_vector(flat, row, difference) for row, difference in product(rows, differences)}
            branches.discard(None)
            branches.discard(flat)
            stack.extend((branch, anchor) for branch in sorted(branches, reverse=True))


def _components(table, support):
    """Group monomials connected by a collision in the cleared equations."""
    parent = {key: key for key in table}

    def root(key):
        while parent[key] != key:
            key = parent[key]
        return key

    seen = {}
    for key in table:
        for exponent in support:
            frequency = _translate(key, exponent)
            first = seen.setdefault(frequency, key)
            parent[root(key)] = root(first)
    groups = {}
    for key in table:
        groups.setdefault(root(key), []).append(key)
    components = {}
    for group in groups.values():
        components.update(dict.fromkeys(group, tuple(group)))
    return components


def analyze_saturated_steps(problem, degree, width, *, polynomial=False, base_lattice=None):
    """Compute the degree union and minimal lattice witnesses at this width."""
    degree, width = index(degree), index(width)
    if min(degree, width) < 0:
        raise ValueError("degree and width must be nonnegative")
    if len(problem.group) != 1 or problem.support_rank != problem.rank:
        raise ValueError("use split coordinates spanning the observable rational lattice")
    base = _basis(base_lattice, problem.rank)
    search = _Search(problem, polynomial, degree, base)
    if not problem.rank:
        search._record((), (), LatticeRequirement(base, 1))
    elif degree and width >= problem.rank and (not polynomial or problem.laurent is not None):
        # Store the support characters themselves when there is room.
        exponents = (set().union(*problem.laurent) if polynomial else set(problem.support)) - {problem.zero}
        if len(exponents) <= width:
            weights = tuple(sorted(exponents))
            decoder = problem.test_characters(weights, degree, polynomial=polynomial)
            assert decoder is not None
            search.witnesses.append(SaturatedStepWitness(LatticeRequirement(base, 1), (1,) * len(weights),
                                                        weights, decoder.denominator, decoder.numerators))
        else:
            # Any budget below width can be padded by zero characters of cost one.
            for costs in _profiles(width):
                if len(costs) < problem.rank:
                    continue
                if polynomial:
                    search._polynomial(costs)
                else:
                    search._rational(costs)
                if any(w.lattice.index == 1 for w in search.witnesses):
                    break
    return SaturatedStepAnalysis(width, degree, tuple(sorted(search.witnesses, key=lambda w: w.lattice.index)))

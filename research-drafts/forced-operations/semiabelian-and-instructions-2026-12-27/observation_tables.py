"""Exact integer-pattern and fixed-minor checks for tables of readings.

Rows are observations, and a column of index readings is considered
modulo adding a constant to all its entries. The finite torus partition
works with supplied rows and equations; it does not run a Mordell--Lang
algorithm or assert an effective bound on the number of infinite classes.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import gcd

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def _table(rows):
    rows = tuple(tuple(row) for row in rows)
    if not rows or any(len(row) != len(rows[0]) or any(type(x) is not int for x in row) for row in rows):
        raise ValueError("provide a nonempty rectangular integer table")
    return rows


def normalized_columns(rows):
    """Column vectors in the quotient by constants, using the first row."""
    rows = _table(rows)
    return tuple(tuple(row[i] - rows[0][i] for row in rows[1:]) for i in range(len(rows[0])))


def column_clusters(rows):
    clusters = {}
    for i, vector in enumerate(normalized_columns(rows)):
        clusters.setdefault(vector, []).append(i)
    return tuple(tuple(members) for members in clusters.values())


def _combination(coefficients, columns, rows):
    return tuple(sum(a * v[i] for a, v in zip(coefficients, columns)) for i in range(rows))


def relation_patterns(rows, patterns, dimension):
    """Return a listed relation for each D-subset, with None for a missing relation."""
    columns = normalized_columns(rows)
    patterns = tuple(dict.fromkeys(map(tuple, patterns)))
    if (type(dimension) is not int or dimension < 1 or not patterns
            or any(len(p) != dimension or not any(p) or any(type(a) is not int for a in p) for p in patterns)):
        raise ValueError("provide nonzero integral patterns of width D")
    height = len(columns[0]) if columns else 0
    return {idx: next((p for p in patterns if not any(_combination(p, tuple(columns[i] for i in idx), height))), None)
            for idx in combinations(range(len(columns)), dimension)}


@cache
def coefficient_bound(anchor_count, bound):
    """Count primitive representations with positive denominator <= B."""
    if type(anchor_count) is not int or anchor_count < 0 or type(bound) is not int or bound < 1:
        raise ValueError("nonnegative anchor count and positive coefficient bound required")
    return sum(int(sp.mobius(d)) * (bound // d) * (2 * (bound // d) + 1)**anchor_count
               for d in range(1, bound + 1))


@dataclass(frozen=True)
class Representation:
    denominator: int
    numerators: tuple


@dataclass(frozen=True)
class ClusterResult:
    anchors: tuple
    clusters: tuple
    representations: dict
    upper_bound: int
    counterexample: tuple | None = None


def _represent(vector, anchors, bound):
    """Find a bounded relation with nonzero coefficient at the new vector."""
    if not any(vector):
        return Representation(1, (0,) * len(anchors))
    width = len(anchors)
    if not width:
        return None
    matrix = sp.Matrix(len(vector), width + 1, [a for row in zip(*anchors, vector) for a in row])
    relations = matrix.nullspace()
    if not relations or not any(v[-1] for v in relations):
        return None
    if len(relations) == 1:
        relation = relations[0]
        denominator = sp.ilcm(*(x.q for x in relation))
        values = tuple(int(x * denominator) for x in relation)
        if max(map(abs, values)) > bound:
            return None
        return _primitive(values[:-1], -values[-1])

    split = width // 2
    digits = range(-bound, bound + 1)
    seen = {}
    for coefficients in product(digits, repeat=split):
        value = _combination(coefficients, anchors[:split], len(vector))
        seen.setdefault(value, coefficients)
    for coefficients in product(digits, repeat=width - split):
        right = _combination(coefficients, anchors[split:], len(vector))
        for a in range(1, bound + 1):
            required = tuple(a * x - y for x, y in zip(vector, right))
            if required in seen:
                return _primitive((*seen[required], *coefficients), a)
    return None


def _primitive(numerators, denominator):
    common = gcd(denominator, *numerators)
    if denominator < 0:
        common = -common
    return Representation(denominator // common, tuple(x // common for x in numerators))


def recover_clusters(rows, dimension, bound):
    """Greedily recover exact types from the bounded-relation hypothesis.

    A counterexample is a D-tuple with no relation of the given bound.
    Otherwise every representative has a primitive coefficient certificate
    in the chosen anchors. The anchors themselves need no extra terms in
    the bound: each has denominator 1 and a unit coefficient vector.
    """
    if type(dimension) is not int or dimension < 1 or type(bound) is not int or bound < 1:
        raise ValueError("positive relation width and coefficient bound required")
    columns = normalized_columns(rows)
    clusters = column_clusters(rows)
    indices, vectors, represented = [], [], {}
    for cluster in clusters:
        i = cluster[0]
        relation = _represent(columns[i], vectors, bound)
        if relation is None:
            indices.append(i)
            vectors.append(columns[i])
            if len(indices) == dimension:
                return ClusterResult(tuple(indices), clusters, {}, len(clusters), tuple(indices))
        else:
            represented[i] = relation
    for i in represented:
        form = represented[i]
        represented[i] = Representation(form.denominator, form.numerators + (0,) * (len(indices) - len(form.numerators)))
    for j, i in enumerate(indices):
        represented[i] = Representation(1, tuple(int(k == j) for k in range(len(indices))))
    return ClusterResult(tuple(indices), clusters, represented, coefficient_bound(len(indices), bound))


def separating_direction(rows, *, distinct_from_zero=True):
    """An integral row-difference combination separating all column types."""
    rows = _table(rows)
    vectors = tuple(tuple(a - b for a, b in zip(row, rows[0])) for row in rows[1:])
    columns = normalized_columns(rows)
    types = tuple(dict.fromkeys(columns))
    if distinct_from_zero and (0,) * len(vectors) not in types:
        types += ((0,) * len(vectors),)
    pairs = len(types) * (len(types) - 1) // 2
    for t in range(pairs * max(0, len(vectors) - 1) + 1):
        weights = tuple(t**j for j in range(len(vectors)))
        values = tuple(sum(w * x for w, x in zip(weights, col)) for col in types)
        if len(set(values)) == len(values):
            return tuple(sum(w * x for w, x in zip(weights, col)) for col in columns), weights
    raise AssertionError("the finite union of difference hyperplanes could not exhaust the search")


@dataclass(frozen=True)
class FixedMinor:
    rows: tuple
    coordinates: tuple
    pivot: int
    numerator: object
    denominator: object

    @property
    def order(self):
        return len(self.rows)


def fixed_evaluation_minor(pencils, values):
    """Find a rank minor nonzero with independent scalar readings.

    Its specialization with only the last reading variable is
    numerator - X*denominator. A witnessed common kernel vector
    nonzero on the denominator rows gives the necessary exterior rows.
    """
    pencils = tuple((tuple(p), tuple(q)) for p, q in pencils)
    values = tuple(map(sp.sympify, values))
    if not pencils or len(pencils) != len(values):
        raise ValueError("one pencil and one numerical value per row are required")
    width = len(pencils[0][0])
    if width < 1 or any(len(p) != width or len(q) != width for p, q in pencils):
        raise ValueError("all rows must have one common positive width")
    matrix = sp.Matrix([[sp.simplify(x - f * y) for x, y in zip(p, q)] for (p, q), f in zip(pencils, values)])
    rows = tuple(matrix.T.rref()[1])
    if len(rows) >= min(matrix.rows, matrix.cols):
        raise ValueError("a rank-deficient family with an unused row is required")
    base = matrix[list(rows), :]
    for q in (q for _, q in pencils):
        if len(base.col_join(sp.Matrix([q])).rref()[1]) <= len(rows):
            raise ValueError("a denominator row lies in the witnessed row span")
    j = next(i for i in range(len(pencils)) if i not in rows)
    p, q = pencils[j]
    augmented = base.col_join(sp.Matrix([q]))
    coordinates = tuple(augmented.rref()[1])
    den = sp.simplify(augmented[:, list(coordinates)].det())
    num = sp.simplify(base.col_join(sp.Matrix([p]))[:, list(coordinates)].det())
    assert den != 0 and sp.simplify(num - values[j] * den) == 0
    return FixedMinor((*rows, j), coordinates, j, num, den)


def common_pencil_minor(pencils, value_rows):
    """Choose a multi-affine minor using a recorded row of maximal rank."""
    pencils = tuple(pencils)
    value_rows = tuple(tuple(map(sp.sympify, row)) for row in value_rows)
    if not value_rows or not pencils or any(len(row) != len(pencils) for row in value_rows):
        raise ValueError("each recorded row needs one value per pencil")

    def rank(row):
        return sp.Matrix([[sp.cancel(a - x * b) for a, b in zip(p, q)]
                          for (p, q), x in zip(pencils, row)]).rank()

    index = max(range(len(value_rows)), key=lambda i: rank(value_rows[i]))
    return index, fixed_evaluation_minor(pencils, value_rows[index])


def formal_minor(pencils, chosen, numerators, denominators):
    """Clear each reading denominator in the selected symbolic minor."""
    rows = []
    for i in chosen.rows:
        p, q = pencils[i]
        rows.append([denominators[i] * p[k] - numerators[i] * q[k] for k in chosen.coordinates])
    return sp.expand(sp.Matrix(rows).det())


def laurent_terms(expression, variables):
    """Return coefficient/exponent pairs after combining equal Laurent monomials."""
    variables = tuple(variables)
    terms = []
    for term in sp.Add.make_args(sp.expand(expression)):
        if term == 0:
            continue
        exponents = tuple(term.as_powers_dict().get(x, sp.Integer(0)) for x in variables)
        if any(not exponent.is_Integer for exponent in exponents):
            raise ValueError("Laurent exponents must be integral")
        coefficient = sp.simplify(term / sp.prod(x**a for x, a in zip(variables, exponents)))
        if coefficient.free_symbols.intersection(variables):
            raise ValueError("the selected expression is not Laurent")
        terms.append((coefficient, tuple(map(int, exponents))))
    return tuple(terms)


@dataclass(frozen=True)
class AffineSlice:
    rows: tuple
    equations: tuple
    blocks: tuple

    def contains(self, row):
        return len(row) == len(self.rows[0]) and all(sum(a * b for a, b in zip(p, row)) == c
                                                    for p, c in self.equations)

    def direction(self, shift):
        return len(shift) == len(self.rows[0]) and all(sum(a * b for a, b in zip(p, shift)) == 0
                                                      for p, _ in self.equations)

    def lattice_basis(self):
        """An integral basis of the actual difference lattice, without saturation."""
        differences = tuple(tuple(a - b for a, b in zip(row, self.rows[0])) for row in self.rows[1:])
        width = len(self.rows[0])
        matrix = sp.Matrix(width, len(differences), [a for col in zip(*differences) for a in col])
        columns = hermite_normal_form(matrix)
        return tuple(tuple(map(int, columns[:, j])) for j in range(columns.cols))

    def supported_relation(self, columns):
        columns = tuple(columns)
        allowed = set(columns)
        return next((tuple(coeffs[i] for i in columns) for coeffs, _ in self.equations
                     if any(coeffs) and all(i in allowed for i, t in enumerate(coeffs) if t)), None)


def _normalize_terms(equations, width, field):
    output = []
    for equation in equations:
        combined = {}
        for c, exponents in equation:
            if len(exponents) != width or any(type(a) is not int for a in exponents):
                raise ValueError("every Laurent term needs one integer exponent per variable")
            exponents = tuple(exponents)
            combined[exponents] = combined.get(exponents, field.zero) + field.convert(c)
        output.append(tuple((c, exponents) for exponents, c in combined.items() if c))
    return tuple(output)


def _specialize(terms, row, origins, steps, field):
    rank = len(steps)
    result = []
    for c, exponents in terms:
        value = c
        for i, j in enumerate(row):
            for k, (u, e) in enumerate(zip(origins, steps)):
                a = exponents[i * rank + k]
                value *= u**a * e**(j * a)
        result.append(value)
    return tuple(result)


def _zero_blocks(values, field):
    if sum(values, field.zero) != field.zero:
        raise ValueError("the supplied Laurent equations do not vanish on the table")
    rest = tuple(range(len(values)))
    blocks = []
    while rest:
        block = next(b for n in range(1, len(rest) + 1) for b in combinations(rest, n)
                     if sum((values[i] for i in b), field.zero) == field.zero)
        blocks.append(block)
        rest = tuple(i for i in rest if i not in block)
    return tuple(blocks)


def _equations_for_blocks(row, terms, blocks, rank):
    equations = []
    for block in blocks:
        ref = terms[block[0]][1]
        for i in block[1:]:
            delta = tuple(a - b for a, b in zip(terms[i][1], ref))
            for k in range(rank):
                vector = tuple(delta[j] for j in range(k, len(delta), rank))
                if any(vector):
                    common = gcd(*vector)
                    if next(a for a in vector if a) < 0:
                        common = -common
                    vector = tuple(a // common for a in vector)
                    equations.append((vector, sum(a * b for a, b in zip(vector, row))))
    return tuple(dict.fromkeys(equations))


def partition_torus_rows(rows, steps, origins, equations, *, field=sp.QQ):
    """Construct the finite vanishing-block partition and its affine slices.

    Exponents are ordered by column, then torus coordinate. Grouping by
    exact integral exponent ratios avoids any need to infer multiplicative
    independence from numerical values.
    """
    rows = _table(rows)
    steps, origins = tuple(map(field.convert, steps)), tuple(map(field.convert, origins))
    rank = len(steps)
    if not rank or len(origins) != rank or not all(steps) or not all(origins):
        raise ValueError("matching nonzero torus steps and origins are required")
    terms = _normalize_terms(equations, len(rows[0]) * rank, field)
    cells = defaultdict(list)
    for row in rows:
        blocks = tuple(_zero_blocks(_specialize(f, row, origins, steps, field), field) for f in terms)
        constraints = tuple(dict.fromkeys(eq for f, bs in zip(terms, blocks)
                                          for eq in _equations_for_blocks(row, f, bs, rank)))
        cells[blocks, constraints].append(row)
    return tuple(AffineSlice(tuple(cell), equations, blocks) for (blocks, equations), cell in cells.items())


def formal_shift_holds(row, shift, cocharacter, steps, origins, equations, *, field=sp.QQ):
    """Check the substituted Laurent equations as exact polynomials in t."""
    steps, origins = tuple(map(field.convert, steps)), tuple(map(field.convert, origins))
    row, shift, cocharacter = tuple(row), tuple(shift), tuple(cocharacter)
    rank = len(steps)
    if (not rank or len(origins) != rank or len(cocharacter) != rank or len(row) != len(shift)
            or not all(steps) or not all(origins)):
        raise ValueError("incompatible torus data and formal shift")
    terms = _normalize_terms(equations, len(row) * rank, field)
    weights = tuple(a * b for a in shift for b in cocharacter)
    for f in terms:
        totals = {}
        for (_, exponents), coefficient in zip(f, _specialize(f, row, origins, steps, field)):
            powers = sum(a * b for a, b in zip(exponents, weights))
            totals[powers] = totals.get(powers, field.zero) + coefficient
        if any(totals.values()):
            return False
    return True


def attainable_orders(functions, variable):
    """All finite orders at zero of the constant-linear span of Laurent functions."""
    support_rows = [dict((exponents[0], coefficient) for coefficient, exponents in laurent_terms(f, (variable,)))
                    for f in functions]
    exponents = sorted({a for row in support_rows for a in row})
    matrix = sp.Matrix([[row.get(e, 0) for e in exponents] for row in support_rows])
    return tuple(exponents[i] for i in matrix.rref()[1])


@dataclass(frozen=True)
class EvaluationLocus:
    blocks: tuple
    minors: tuple
    denominators: tuple

    def freeze(self, points):
        """Freeze the first a evaluation points, retaining the last symbolic block."""
        points = tuple(tuple(point) for point in points)
        if len(points) != len(self.blocks) - 1 or any(len(p) != len(self.blocks[0]) for p in points):
            raise ValueError("provide exactly the frozen evaluation points")
        substitution = {x: value for block, point in zip(self.blocks, points) for x, value in zip(block, point)}
        if any(not sp.cancel(q.subs(substitution, simultaneous=True))
               for denominators in self.denominators[:-1] for q in denominators):
            raise ValueError("a frozen point is outside the basis chart")
        return tuple(sp.cancel(f.subs(substitution, simultaneous=True)) for f in self.minors)


def fixed_evaluation_locus(basis, coordinates, rank):
    """Build the universal rank minors before any evaluation points are frozen.

    These are rational equations, to be used on the open chart where the
    basis is regular. Clearing factors that vanish on that chart is not
    part of the construction.
    """
    basis, coordinates = tuple(map(sp.cancel, basis)), tuple(coordinates)
    if not coordinates or type(rank) is not int or not 0 <= rank < len(basis):
        raise ValueError("supply a nonempty point chart and a basis with more than rank functions")
    blocks = tuple(tuple(sp.Dummy(f"s{i}_{j}") for j in range(len(coordinates))) for i in range(rank + 1))
    values = sp.Matrix([[f.subs(dict(zip(coordinates, block)), simultaneous=True) for f in basis]
                        for block in blocks])
    minors = tuple(sp.cancel(values[:, list(choice)].det())
                   for choice in combinations(range(len(basis)), rank + 1))
    denominators = tuple(tuple(sp.denom(v) for v in values[i, :]) for i in range(values.rows))
    return EvaluationLocus(blocks, minors, denominators)


def evaluation_row_basis(basis, coordinates, points):
    """Independent rows among the recorded evaluations."""
    basis, coordinates = tuple(map(sp.sympify, basis)), tuple(coordinates)
    points = tuple(tuple(p) for p in points)
    if any(len(p) != len(coordinates) for p in points):
        raise ValueError("evaluation point has wrong chart dimension")
    rows = [[sp.cancel(f.subs(dict(zip(coordinates, p)), simultaneous=True)) for f in basis] for p in points]
    matrix = sp.Matrix(len(points), len(basis), [x for row in rows for x in row])
    return tuple(matrix.T.rref()[1])


def _integer_fiber(matrix, rhs):
    """One point and a kernel basis for an integer linear system."""
    n = matrix.cols
    if not matrix.rows or not n:
        return None if any(rhs) else (sp.zeros(n, 1), sp.eye(n))
    diagonal, left, right = (x.to_Matrix() for x in smith_normal_decomp(
        DomainMatrix.from_Matrix(matrix).convert_to(sp.ZZ)))
    transformed = left * rhs
    y, free = sp.zeros(n, 1), list(range(n))
    for i, value in enumerate(transformed):
        pivot = diagonal[i, i] if i < n else 0
        if not pivot:
            if value:
                return None
            continue
        if value % pivot:
            return None
        y[i] = value / pivot
        free.remove(i)
    return right * y, right[:, free]


@dataclass(frozen=True)
class IndexLattice:
    """An affine lattice with integral direction generators in column order."""

    origin: tuple
    directions: tuple

    def __post_init__(self):
        if any(type(a) is not int for a in self.origin) or any(
                len(column) != len(self.origin) or any(type(a) is not int for a in column)
                for column in self.directions):
            raise ValueError("an affine lattice needs matching integral directions")

    def matrix(self):
        return sp.Matrix(len(self.origin), len(self.directions), [x for row in zip(*self.directions) for x in row])

    def contains(self, point):
        if len(point) != len(self.origin) or any(type(x) is not int for x in point):
            return False
        rhs = sp.Matrix(len(point), 1, [x - a for x, a in zip(point, self.origin)])
        return _integer_fiber(self.matrix(), rhs) is not None

    def freeze_prefix(self, coordinates):
        """Intersect with the fixed coordinates and project to the rest."""
        coordinates = tuple(coordinates)
        count = len(coordinates)
        if count > len(self.origin) or any(type(x) is not int for x in coordinates):
            raise ValueError("provide an integral prefix of the ambient coordinates")
        matrix = self.matrix()
        rhs = sp.Matrix(count, 1, [x - y for x, y in zip(coordinates, self.origin)])
        fiber = _integer_fiber(matrix[:count, :], rhs)
        if fiber is None:
            return None
        point, kernel = fiber
        tail = matrix[count:, :]
        origin = sp.Matrix(len(self.origin) - count, 1, self.origin[count:]) + tail * point
        directions = hermite_normal_form(tail * kernel)
        return IndexLattice(tuple(map(int, origin)),
                            tuple(tuple(map(int, directions[:, j])) for j in range(directions.cols)))

    def rational_normals(self):
        """Integral normals to the rational span, paired with affine constants."""
        normals = []
        for column in self.matrix().T.nullspace():
            scale = sp.ilcm(1, *(x.q for x in column))
            normal = tuple(int(x * scale) for x in column)
            common = gcd(*normal) * (1 if next(x for x in normal if x) > 0 else -1)
            normal = tuple(x // common for x in normal)
            normals.append((normal, sum(a * b for a, b in zip(normal, self.origin))))
        return tuple(normals)

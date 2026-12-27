"""Construct and verify prescribed field-degree generators for unit steps."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from operator import index

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from unit_step import UnitStepAnalysis, UnitStepCover


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def unit(dimension, position):
    return tuple(int(j == position) for j in range(dimension))


def primitive(vector):
    rational = tuple(map(Fraction, vector))
    denominator = lcm(*(x.denominator for x in rational))
    integer = tuple(int(denominator * x) for x in rational)
    divisor = gcd(*integer)
    return tuple(x // divisor for x in integer)


def facets(vertices):
    """Get the primitive integral facet normals of the full-dimensional cone."""
    rank = len(vertices[0])
    normals = set()
    for face in combinations(vertices, rank - 1):
        kernel = Matrix(face).nullspace()
        if len(kernel) != 1:
            continue
        normal = primitive(kernel[0])
        projections = tuple(dot(normal, vertex) for vertex in vertices)
        if min(projections) >= 0:
            normals.add(normal)
        elif max(projections) <= 0:
            normals.add(tuple(-x for x in normal))
    return tuple(sorted(normals))


@dataclass(frozen=True)
class DegreeConstruction:
    degrees: tuple
    anchors: tuple
    pairs: tuple
    columns: tuple
    target_sum: tuple
    support_rows: tuple
    decoder_degree: int
    packing_base: int
    packing: tuple

    @property
    def width(self):
        return len(self.target_sum)

    @property
    def support(self):
        return tuple(sorted(dot(row, self.packing) for row in self.support_rows))


def construct(degrees):
    """Construct positive primitive scalar support for a finite degree set."""
    degrees = tuple(sorted({index(d) for d in degrees}))
    if not degrees or min(degrees) < 1:
        raise ValueError("supply a nonempty list of positive degree generators")
    bits = 1 + (len(degrees) - 1).bit_length()
    rank = bits + 3
    anchors = ((1, 0, *(0,) * bits, 0), *((1, 0, *unit(bits, j), 0) for j in range(bits)))
    selectors = tuple((0, *(i >> j & 1 for j in range(bits - 1))) for i in range(len(degrees)))
    pairs = tuple(((1, 1, *a, d), (1, 1, *(1 - x for x in a), -d))
                  for a, d in zip(selectors, degrees))
    vertices = tuple(sorted((*anchors, *(column for pair in pairs for column in pair))))
    target_sum = (rank, 2, *(2,) * bits, 0)
    height = unit(rank, 0)

    rows = set(facets(vertices))
    rows.add(height)
    for j in range(1, rank):
        shift = -min(vertex[j] for vertex in vertices)
        rows.add((shift, *unit(rank, j)[1:]))
    existing_bound = max(dot(row, target_sum) for row in rows)
    force_bound = max(abs(rank * vertex[j] - target_sum[j]) for vertex in vertices for j in range(1, rank))
    height_bound = 1 + max(existing_bound // rank, force_bound)
    rows.add((height_bound, *(0,) * (rank - 1)))
    for j in range(1, rank):
        coordinate = unit(rank, j)[1:]
        rows.add((height_bound - target_sum[j], *(rank * x for x in coordinate)))
        rows.add((height_bound + target_sum[j], *(-rank * x for x in coordinate)))
    support_rows = tuple(sorted(rows))

    b = rank * height_bound
    coefficient_bound = max(b, max(abs(x) for row in support_rows for x in row))
    packing_bound = 2 * (rank + 1) * b**rank * coefficient_bound
    modulus = lcm(*degrees)
    base = 1 + modulus * (1 + packing_bound // modulus)
    low_digits = (1, 2 * base, *(base**j for j in range(2, rank - 1)), 2 * base**(rank - 1))
    packing = tuple(x + 2 * base**rank * y for x, y in zip(low_digits, target_sum))
    return DegreeConstruction(degrees, anchors, pairs, vertices, target_sum, support_rows, b, base, packing)


def verify(data):
    """Enumerate the height-one columns and independently check both field tests."""
    rank, b = data.width, data.decoder_degree
    rows = data.support_rows
    bounding_box = tuple(range(min(column[j] for column in data.columns),
                               max(column[j] for column in data.columns) + 1) for j in range(rank))
    columns = tuple(c for c in product(*bounding_box) if all(dot(row, c) >= 0 for row in rows))
    assert columns == data.columns
    assert all(0 <= dot(row, data.target_sum) <= b for row in rows)
    assert all(dot(row, data.target_sum) for row in rows)
    smith = smith_normal_form(Matrix(rows), domain=ZZ)
    assert all(abs(smith[j, j]) == 1 for j in range(rank))

    expected = {tuple(sorted((*data.anchors, *pair))): q for pair, q in zip(data.pairs, data.degrees)}
    successful = {}
    for basis in combinations(columns, rank):
        total = tuple(map(sum, zip(*basis)))
        if any(dot(row, total) > b for row in rows):
            continue
        matrix = Matrix(list(zip(*basis)))
        determinant = abs(matrix.det())
        if not determinant:
            continue
        assert basis in expected and determinant == 2 * expected[basis]
        successful[basis] = matrix.inv()
    assert set(successful) == set(expected)

    support_with_rows = sorted((dot(row, data.packing), row) for row in rows)
    support = tuple(a for a, _ in support_with_rows)
    assert support == data.support and min(support) > 0 and gcd(*support) == 1
    assert len(support) == len(set(support))
    assert data.packing_base > 2 * (rank + 1) * b**rank * max(b, max(abs(x) for row in rows for x in row))
    target = Matrix([row for _, row in support_with_rows])
    covers = []
    for basis, inverse in successful.items():
        weights = tuple(map(Fraction, inverse * Matrix(data.packing)))
        monomials = tuple(tuple(dot(row, column) for column in basis) for _, row in support_with_rows)
        cover = UnitStepCover(weights, monomials)
        assert cover.denominator == expected[basis] and len(set(weights)) == rank
        assert Matrix(monomials) * Matrix(weights) == target * Matrix(data.packing)
        covers.append(cover)

        # At separate torus primes the t and z valuation coordinates are doubled.
        denominators = []
        for j in range(rank):
            factor = 2 if j in (1, rank - 1) else 1
            denominators.append(lcm(*(Fraction(factor * x).denominator for x in inverse[:, j])))
        assert denominators == [1] * (rank - 1) + [expected[basis]]
    return UnitStepAnalysis(support, b, rank, tuple(covers))


if __name__ == "__main__":
    for values in ((1,), (19,), (2, 3), (13, 29), (4, 6, 9), (6, 10, 15, 21, 35)):
        data = construct(values)
        result = verify(data)
        assert result.field_degree_generators == values
        assert all((result.cover_for_degree(d) is not None) == any(d % q == 0 for q in values)
                   for d in range(1, 4 * max(values) + 1))
        print(f"degrees {values} at width {data.width}, decoder degree {data.decoder_degree}, "
              f"{len(data.columns)} columns, {len(result.support)} positive exponents")

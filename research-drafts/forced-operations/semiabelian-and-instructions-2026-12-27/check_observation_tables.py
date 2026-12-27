"""Exact replay of bounded column patterns and the torus minor partition."""

from fractions import Fraction
from itertools import combinations, product

import sympy as sp

from observation_tables import (
    IndexLattice, attainable_orders, coefficient_bound, column_clusters, common_pencil_minor,
    evaluation_row_basis, fixed_evaluation_locus, fixed_evaluation_minor,
    formal_minor, formal_shift_holds, laurent_terms, normalized_columns,
    partition_torus_rows, recover_clusters, relation_patterns, separating_direction,
)


def literal_relation(columns, bound):
    return any(any(cs) and not any(sum(a * x for a, x in zip(cs, values)) for values in zip(*columns))
               for cs in product(range(-bound, bound + 1), repeat=len(columns)))


def replay_representations(rows, result):
    columns = normalized_columns(rows)
    assert result.clusters == column_clusters(rows)
    assert len(result.clusters) <= result.upper_bound
    for cluster in result.clusters:
        i = cluster[0]
        assert all(columns[j] == columns[i] for j in cluster)
        p = result.representations[i]
        assert p.denominator > 0
        assert tuple(p.denominator * x for x in columns[i]) == tuple(
            sum(a * columns[j][k] for j, a in zip(result.anchors, p.numerators))
            for k in range(len(columns[i]))
        )


def max_rational_pairwise(bound):
    """Exact clique computation for the tiny D=2 bounds in this check."""
    candidates = tuple(sorted({Fraction(a, b) for a, b in product(range(1, bound + 1), repeat=2)}))
    adjacency = {x: {y for y in candidates if y > x and max((y / x).numerator, (y / x).denominator) <= bound}
                 for x in candidates}

    def visit(candidates, size, best):
        while candidates and size + len(candidates) > best:
            x = min(candidates)
            candidates.remove(x)
            best = visit(candidates & adjacency[x], size + 1, best)
        return max(size, best)

    return visit(set(candidates) - {Fraction(1)}, 1, 0)


def check_clusters():
    assert coefficient_bound(0, 8) == 1
    assert coefficient_bound(2, 2) == 41
    for bound in range(1, 9):
        slopes = tuple(range(-bound, bound + 1))
        rows = ((4,) * len(slopes), tuple(4 + x for x in slopes))
        result = recover_clusters(rows, 2, bound)
        assert result.counterexample is None and len(result.clusters) == 2 * bound + 1
        assert max_rational_pairwise(bound) == bound
        replay_representations(rows, result)

    width = 9
    rows = ((0, 0), (1, width))
    assert literal_relation(normalized_columns(rows), width)
    fails = recover_clusters(rows, 2, width - 1)
    assert fails.counterexample == (0, 1)
    assert not literal_relation(normalized_columns(rows), width - 1)
    # The two largest anchors are rationally dependent but have no short
    # relation. Each group also contains a column differing by a constant.
    rows = ((0, 0, 0, 6, 0), (1, 100, 101, 107, -1), (2, 200, 202, 208, -2))
    patterns = tuple(p for p in product((-1, 0, 1), repeat=3) if any(p))
    found = relation_patterns(rows, patterns, 3)
    assert all(found.values())
    result = recover_clusters(rows, 3, 1)
    assert result.anchors == (0, 1) and result.clusters == ((0,), (1,), (2, 3), (4,))
    replay_representations(rows, result)

    # Small coefficients do not make the rational representation unique.
    # The anchors 1,2,4 are B-independent for B=1, yet 3=1+2=4-1.
    rows = ((0, 0, 0, 0), (1, 2, 4, 3))
    result = recover_clusters(rows, 4, 1)
    assert result.anchors == (0, 1, 2)
    replay_representations(rows, result)

    # A maximal bounded-independent sublist need not have maximum size.
    # Its representations still certify the cluster bound, while the
    # separate premise checker detects the missing triple relation.
    rows = ((0, 0, 0, 0), (1, 5, 4, 6))
    greedy = recover_clusters(rows, 3, 1)
    assert greedy.anchors == (0, 1) and greedy.counterexample is None
    assert relation_patterns(rows, patterns, 3)[0, 2, 3] is None
    replay_representations(rows, greedy)
    print("Cluster bounds: primitive coefficient counts verified, exact D=2 maxima 2B+1 for B=1,...,8, and large-ratio adversaries checked")


def check_directions_and_orders():
    rows = ((0, 0, 4, 7), (1, 0, 5, 6), (0, 1, 4, 9), (2, -1, 6, 3))
    direction, coefficients = separating_direction(rows)
    assert direction[0] == direction[2] and len(set(direction)) == 3 and all(direction)
    assert direction == tuple(sum(c * (row[j] - rows[0][j]) for c, row in zip(coefficients, rows[1:]))
                              for j in range(4))
    t = sp.Symbol("t")
    orders = attainable_orders((1 + t, t + t**3, t**3 + t**7, t**7), t)
    assert orders == (0, 1, 3, 7)
    assert len({a - b for a, b in product(orders, repeat=2) if a != b}) == 12
    a = Fraction(3, 2)
    for d in (-5, -2, 1, 4):
        u = a * t**d
        p, q = u**2 + 2 * u + 3, 2 * u**2 + u + 3
        c = 1 if d > 0 else Fraction(1, 2)
        assert attainable_orders((p - c * q,), t)[0] - attainable_orders((q,), t)[0] == abs(d)
    print("Orbit valuation replay: joint cancellations reveal orders 0,1,3,7 and all 12 nonzero differences; the two asymptotic subtractions agree")


def make_minor_family(rows, pencils, f_num, f_den, step):
    """Build a nonzero rank minor for every D-subset at one fixed row."""
    variables = sp.symbols(f"z0:{len(pencils)}")
    width = len(pencils[0][0])
    equations = []
    for subset in combinations(range(len(pencils)), width):
        local = tuple(pencils[i] for i in subset)
        f = lambda u: sp.simplify(f_num(u) / f_den(u))
        values = tuple(f(step**rows[0][i]) for i in subset)
        selected = fixed_evaluation_minor(local, values)
        assert selected.denominator != 0
        assert sp.simplify(selected.numerator - values[selected.pivot] * selected.denominator) == 0
        numerators = tuple(f_num(variables[i]) for i in subset)
        denominators = tuple(f_den(variables[i]) for i in subset)
        expression = formal_minor(local, selected, numerators, denominators)
        assert expression != 0
        equations.append(laurent_terms(expression, variables))
    return tuple(equations)


def check_torus():
    rows = tuple((n, n + 2, -n, -n - 1) for n in (1, 3, 5, 7))
    pencils = (((1, 1), (-1, 1)), ((1, 4), (-1, 4)), ((1, 1), (1, -1)), ((Fraction(1, 2), 1), (Fraction(1, 2), -1)))
    equations = make_minor_family(rows, pencils, lambda u: u + 1, lambda u: u - 1, sp.Integer(2))
    cell, = partition_torus_rows(rows, (2,), (1,), equations)
    assert cell.rows == rows and cell.contains((2, 4, -2, -3))
    lattice, = cell.lattice_basis()
    assert tuple(abs(a) for a in lattice) == (2, 2, 2, 2)
    assert cell.direction((1, 1, -1, -1)) and all(cell.supported_relation(ij) for ij in combinations(range(4), 2))
    assert formal_shift_holds(rows[1], lattice, (3,), (2,), (1,), equations)
    assert column_clusters(cell.rows) == ((0, 1), (2, 3))

    # A vanishing relation can branch into two affine slices.
    x, y = sp.symbols("x y")
    branched = (laurent_terms((x - y) * (x - 2 * y), (x, y)),)
    examples = ((0, 0), (2, 2), (1, 0), (3, 2), (1, 0))
    cells = partition_torus_rows(examples, (2,), (1,), branched)
    assert {frozenset(row[0] - row[1] for row in c.rows) for c in cells} == {frozenset({0}), frozenset({1})}
    assert sorted(len(c.rows) for c in cells) == [2, 3]
    assert all(formal_shift_holds(cell.rows[0], (3, 3), (1,), (2,), (1,), branched) for cell in cells)
    assert not formal_shift_holds(examples[0], (1, 0), (1,), (2,), (1,), branched)
    print("Fixed torus minors: six nonzero independent-variable minors yield two column clusters; unsaturated differences and a two-cell branch checked")


def check_quadratic_table():
    field = sp.QQ.algebraic_field(sp.sqrt(2))
    e = 3 + 2 * sp.sqrt(2)
    einv = 3 - 2 * sp.sqrt(2)
    rows = tuple((n, n + 1, 2 * n, 2 * n - 1, -n, -2 * n) for n in (1, 2, 3, 4))
    pencils = (
        ((0, 1, 0), (1, 0, 0)), ((0, e, 0), (1, 0, 0)),
        ((0, 0, 1), (1, 0, 0)), ((0, 0, einv), (1, 0, 0)),
        ((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 0, 1)),
    )
    equations = make_minor_family(rows, pencils, lambda u: u, lambda u: 1, e)
    cells = partition_torus_rows(rows, (e,), (1,), equations, field=field)
    assert len(cells) == 1
    cell = cells[0]
    assert all(cell.supported_relation(indices) for indices in combinations(range(len(pencils)), 3))
    assert column_clusters(cell.rows) == ((0, 1), (2, 3), (4,), (5,))
    direction, _ = separating_direction(rows)
    assert set(direction) == {1, 2, -1, -2}
    assert formal_shift_holds(rows[0], direction, (1,), (e,), (1,), equations, field=field)
    B = max(abs(a) for vector, _ in cell.equations for a in vector)
    result = recover_clusters(cell.rows, 3, B)
    assert result.counterexample is None
    replay_representations(cell.rows, result)
    print(f"Quadratic toy: 20 fixed minors over Q(sqrt(2)) induce bounded relations on every triple and recover four column clusters (B={B})")


def check_two_dimensional_torus():
    a, b, c, d = sp.symbols("a b c d")
    equations = (laurent_terms(9 * c * b - 4 * a * d, (a, b, c, d)),)
    rows = ((0, 2), (1, 3), (3, 5))
    cell, = partition_torus_rows(rows, (2, 3), (1, 1), equations)
    assert cell.contains((5, 7)) and not cell.contains((5, 8))
    assert all(formal_shift_holds(row, (4, 4), (m, n), (2, 3), (1, 1), equations)
               for row, (m, n) in product(rows, ((1, 0), (0, 1), (2, -3))))
    print("Rank-two torus: exponent-coordinate constraints preserve the equations under independent formal cocharacters")


def check_frozen_evaluations():
    a, b = sp.symbols("a b")
    basis = (1, a**2, b)
    indices = ((0, 1), (1, 3), (2, 5), (3, 7))
    points = tuple(tuple(2**j for j in row) for row in indices)
    chosen = evaluation_row_basis(basis, (a, b), points)
    assert chosen == (0, 1)
    locus = fixed_evaluation_locus(basis, (a, b), len(chosen))
    equation, = locus.freeze(tuple(points[i] for i in chosen))
    s, t = locus.blocks[-1]
    assert equation == 3 * t - 6 * s**2

    lattice = IndexLattice((0, 1, 1, 3, 0, 1),
                           ((1, 2, 0, 0, 0, 0), (0, 0, 1, 2, 0, 0), (0, 0, 0, 0, 2, 4)))
    cut = lattice.freeze_prefix((0, 1, 1, 3))
    assert cut == IndexLattice((0, 1), ((2, 4),)) and cut.rational_normals() == (((2, -1), -1),)
    assert cut.contains((4, 9)) and not cut.contains((1, 3))
    for j in range(-3, 4):
        u, v = (sp.Rational(2)**(o + j * d) for o, d in zip(cut.origin, cut.directions[0]))
        assert equation.subs({s: u, t: v}) == 0
    assert lattice.freeze_prefix((0, 1, 1, 4)) is None

    divisibility = IndexLattice((0, 0, 0, 0), ((2, 0, 1, 0), (0, 3, 0, 2), (0, 0, 3, 3)))
    assert divisibility.freeze_prefix((1, 3)) is None
    assert divisibility.freeze_prefix((2, 3)) == IndexLattice((1, 2), ((3, 3),))
    try:
        fixed_evaluation_locus((1, 1 / a), (a,), 1).freeze(((0,),))
    except ValueError:
        pass
    else:
        raise AssertionError("freezing at a pole was accepted")
    print("Uniform evaluation step: fixed rank-locus minors freeze to b=2a²; exact lattice fibers retain parity and reject rational-only slices")


def check_rank_variation():
    pencils = (((0, 1, 0), (1, 0, 0)), ((0, 1, 1), (1, 0, 1)), ((1, 1, 0), (1, 0, 0)))
    rows = ((1, 1, 2), (2, Fraction(3, 2), 3))
    t = sp.symbols("t0:3")
    first = fixed_evaluation_minor(pencils, rows[0])
    different = formal_minor(pencils, first, t, (1, 1, 1))
    assert different.subs(dict(zip(t, rows[1]))) != 0
    pos, chosen = common_pencil_minor(pencils, rows)
    assert pos == 1
    equation = formal_minor(pencils, chosen, t, (1, 1, 1))
    assert equation != 0 and all(sp.degree(equation, x) <= 1 for x in t)
    assert all(equation.subs(dict(zip(t, row))) == 0 for row in rows)
    print("Varying ranks: a minor from the first record can fail later; a maximal-rank record gives one nonzero multi-affine relation for all records")


if __name__ == "__main__":
    check_clusters()
    check_directions_and_orders()
    check_torus()
    check_quadratic_table()
    check_two_dimensional_torus()
    check_frozen_evaluations()
    check_rank_variation()

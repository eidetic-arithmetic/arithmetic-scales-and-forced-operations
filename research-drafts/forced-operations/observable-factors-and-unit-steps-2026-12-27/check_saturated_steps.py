"""Exact lattice, polynomial cover, and rational collision-flat replays."""

from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import smith_normal_decomp

from instruction_weights import simplex
from orbit_price import PriceProblem
from saturated_steps import analyze_saturated_steps, positive_rational_step_lattice, required_lattice


def smith_basis(generators):
    """An independent basis calculation using Smith transforms."""
    scale = lcm(*(Fraction(x).denominator for x in generators))
    matrix = (scale * generators.T).applyfunc(int)
    diagonal, left, _ = smith_normal_decomp(matrix, domain=ZZ)
    return (left.inv() * diagonal[:, :matrix.rows]).T / scale


def hnf_replay():
    rng = Random(2901)
    count = 0
    for width, rank in product(range(1, 5), range(1, 4)):
        for rows in range(1, width + 1):
            while True:
                C = Matrix(rows, width, lambda i, j: rng.randrange(-5, 6))
                if C.rank() == rows:
                    break
            D = Matrix(rows, rank, lambda i, j: rng.randrange(-5, 6))
            costs = tuple(rng.randrange(1, 5) for _ in range(width))
            ground = eye(rank) / 2 if (rows + rank) % 2 else eye(rank)
            coefficients = [[C[i, j] * costs[j] for j in range(width)] for i in range(rows)]
            result = required_lattice(coefficients, D.tolist(), costs, base_lattice=ground.tolist())

            diagonal, left, _ = smith_normal_decomp(C, domain=ZZ)
            transformed = left * D
            fixed = Matrix([list(transformed.row(i) / diagonal[i, i]) for i in range(rows)])
            expected = smith_basis(ground.col_join(fixed))
            basis = Matrix(result.basis)
            assert all(x.is_Integer for x in basis * expected.inv())
            assert all(x.is_Integer for x in expected * basis.inv())
            assert result.index == abs(ground.det() / expected.det())
            count += 1
    assert required_lattice(((1,), (1,)), ((0,), (1,)), (1,)) is None
    assert required_lattice(((0,),), ((0,),), (3,)).index == 1
    diagonal = required_lattice(((2, 4),), ((1, 1),), (1, 2))
    assert diagonal.index == 2
    assert all(x.is_Integer for x in Matrix([[Fraction(1, 2), Fraction(1, 2)]]) * Matrix(diagonal.basis).inv())
    assert any(not x.is_Integer for x in Matrix([[Fraction(1, 2), 0]]) * Matrix(diagonal.basis).inv())
    print(f"{count} full-row-rank equality systems agree with independent Smith bases")


def multiply(first, second):
    results = {}
    for (a, x), (b, y) in product(first.items(), second.items()):
        exponent = tuple(i + j for i, j in zip(a, b))
        results[exponent] = results.get(exponent, 0) + x * y
    return {a: x for a, x in results.items() if x}


def verify(problem, analysis):
    """Replay each actual witness by sparse Laurent multiplication."""
    for witness in analysis.witnesses:
        assert sum(witness.costs) <= analysis.width
        if witness.weights:
            basis = Matrix(witness.lattice.basis)
            eta = Matrix([[cost * x for x in row] for row, cost in zip(witness.weights, witness.costs)])
            assert all(x.is_Integer for x in eta * basis.inv())

        def substitute(decoder):
            out = {}
            for powers, value in decoder.items():
                assert sum(powers) <= analysis.degree
                exponent = tuple(sum(u * w[j] for u, w in zip(powers, witness.weights)) for j in range(problem.rank))
                out[exponent] = out.get(exponent, 0) + value
            return {a: c for a, c in out.items() if c}

        denominator = substitute(witness.denominator)
        assert denominator
        for expected, observed in zip(problem.numerators, witness.numerators):
            left = multiply(denominator, {a: problem.field.to_sympy(c) for a, c in expected.items()})
            right = multiply(substitute(observed), {a: problem.field.to_sympy(c) for a, c in problem.denominator.items()})
            assert left == right


def polynomial_examples():
    constant = PriceProblem(({(): 7},), rank=0)
    result = analyze_saturated_steps(constant, 0, 0, polynomial=True)
    assert result.field_degree_generators == (1,) and result.witnesses[0].weights == ()
    verify(constant, result)
    scalar = PriceProblem((dict.fromkeys(((-1,), (1,), (3,)), 1),))
    assert analyze_saturated_steps(scalar, 0, 3, polynomial=True).field_degree_generators == ()
    for width, expected in ((1, ()), (2, (2,)), (3, (1,))):
        result = analyze_saturated_steps(scalar, 2, width, polynomial=True)
        assert result.field_degree_generators == expected
        verify(scalar, result)
    half = positive_rational_step_lattice((4,))
    assert half == ((Fraction(1, 2),),)
    assert analyze_saturated_steps(scalar, 2, 2, polynomial=True, base_lattice=half).field_degree_generators == (1,)
    assert positive_rational_step_lattice((4, 9)) == ((Fraction(1, 2), 0), (0, Fraction(1, 2)))
    oblique_step = Matrix(positive_rational_step_lattice((12, 18)))
    assert abs(oblique_step.det()) == Fraction(1, 3)
    assert all(x.is_Integer for x in Matrix([[2, 1], [1, 2]]) * oblique_step.T)

    axis = ((-1, 0), (1, 0), (3, 0), (0, -1), (0, 1), (0, 3))
    independent = PriceProblem((dict.fromkeys(axis, 1),))
    assert analyze_saturated_steps(independent, 2, 3, polynomial=True).field_degree_generators == ()
    result = analyze_saturated_steps(independent, 2, 4, polynomial=True)
    assert result.field_degree_generators == (4,)
    assert len(result.witnesses) == 1 and result.witnesses[0].lattice.basis == (
        (Fraction(1, 2), 0), (0, Fraction(1, 2))
    )
    assert result.witness_for_lattice(((Fraction(1, 2), 0), (0, 1))) is None
    assert result.witness_for_lattice(((Fraction(1, 2), 0), (0, Fraction(1, 2)))) is not None
    assert tuple(result.witness_for_degree(n) is not None for n in range(1, 5)) == (False, False, False, True)
    verify(independent, result)
    print("the signed scalar support requires even degrees at width two, and base four absorbs its denominator")
    print("two independent copies on split coordinate axes first work at width four and require degrees divisible by four")


def direct_scalar_rational(problem, degree, slots):
    """Enumerate the arrangement independently for one or two scalar weights."""
    monomials = simplex(slots, degree)
    equations = set()
    for u, v in combinations(monomials, 2):
        a = tuple(i - j for i, j in zip(u, v))
        pivot = next(x for x in a if x)
        for (x,), (y,) in product(problem.support, repeat=2):
            equations.add(tuple(Fraction(i, pivot) for i in (*a, y - x)))
    flats = {()}
    for size in range(1, slots + 1):
        for rows in combinations(sorted(equations), size):
            matrix, pivots = Matrix(rows).rref()
            if slots not in pivots and len(pivots) == size:
                flats.add(tuple(tuple(map(Fraction, row)) for row in matrix.tolist()))
    return flats, equations


def check_arrangement(problem, degree, width):
    indices = set()
    profiles = ((1,),) if width == 1 else ((1, 1), (2,))
    for costs in profiles:
        slots = len(costs)
        flats, equations = direct_scalar_rational(problem, degree, slots)
        for flat in flats:
            pivots = {next(i for i, c in enumerate(row[:-1]) if c): row for row in flat}
            free = tuple(i for i in range(slots) if i not in pivots)
            residual = []
            for equation in equations:
                row = equation
                for pivot, old in pivots.items():
                    row = tuple(x - row[pivot] * y for x, y in zip(row, old))
                if any(row):
                    residual.append(row)
            for t in range(1 + slots * len(equations)):
                point = [Fraction(0)] * slots
                for j, i in enumerate(free, 1):
                    point[i] = Fraction(t**j)
                for i, row in pivots.items():
                    point[i] = row[-1] - sum(row[j] * point[j] for j in free)
                if all(sum(a * b for a, b in zip(row, point)) != row[-1] for row in residual):
                    break
            else:
                raise AssertionError("failed to find a generic point of the arrangement flat")
            if problem.test_characters(((x,) for x in point), degree) is None:
                continue
            lattice = required_lattice([row[:-1] for row in flat], [(row[-1],) for row in flat], costs,
                                       base_lattice=((1,),))
            indices.add(lattice.index)
    return tuple(i for i in sorted(indices) if all(i % j for j in indices if j < i))


def rational_examples():
    scalar = PriceProblem((dict.fromkeys(((-1,), (1,), (3,)), 1),))
    quotient = PriceProblem(({(2,): 1},), {(0,): 1, (1,): 1})
    for problem, degree, width, expected in (
        (scalar, 1, 2, ()), (scalar, 2, 2, (1,)),
        (quotient, 1, 1, ()), (quotient, 2, 1, (1,)), (quotient, 1, 2, (1,)),
    ):
        result = analyze_saturated_steps(problem, degree, width)
        assert result.field_degree_generators == expected == check_arrangement(problem, degree, width)
        verify(problem, result)
    assert analyze_saturated_steps(quotient, 2, 2, polynomial=True).field_degree_generators == ()

    crossed = PriceProblem(({(1, 0): 1, (0, 1): 1},), {(0, 0): 1, (1, 1): 1})
    result = analyze_saturated_steps(crossed, 2, 2)
    assert result.field_degree_generators == (1,)
    verify(crossed, result)
    print("five rational searches agree with an unpruned scalar arrangement oracle")
    print("a split rank-two rational numerator and denominator replay at width two over the ground field")


if __name__ == "__main__":
    hnf_replay()
    polynomial_examples()
    rational_examples()

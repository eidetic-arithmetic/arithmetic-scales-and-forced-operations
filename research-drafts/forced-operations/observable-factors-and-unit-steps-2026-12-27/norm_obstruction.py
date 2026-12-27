"""Exact norm-phase systems and the signed quintic pairing certificate."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import lcm, prod

from sympy import Matrix, Symbol, ZZ, discriminant, eye, factor_list, factorint, isprime
from sympy.matrices.normalforms import smith_normal_decomp
from sympy.polys.matrices import DomainMatrix

from instruction_weights import _extend, simplex
from orbit_price import PriceProblem, _affine_characters, _register_table, _rows_for_collision, _translate
from saturated_steps import _basis, _profiles, _required


@dataclass(frozen=True)
class PhaseRow:
    multiplicities: tuple
    phase: int
    active: tuple | None = None


def norm_phases(sizes, modulus, rows):
    """Find simultaneous phases relative to torsion-free norms, or None.

    Polynomial rows use nonnegative multiplicities. For a rational ratio
    give signed differences and the union of the two active orbit sets.
    """
    sizes = tuple(sizes)
    rows = tuple(rows)
    if min(sizes, default=1) < 1 or modulus < 1:
        raise ValueError("orbit sizes and root-of-unity order must be positive")
    if not rows:
        return (0,) * len(sizes)
    coefficients = []
    target = []
    for row in rows:
        if len(row.multiplicities) != len(sizes):
            raise ValueError("each row needs one multiplicity per orbit")
        used = {i for i, u in enumerate(row.multiplicities) if u}
        active = used if row.active is None else set(row.active)
        if not used <= active or not active <= set(range(len(sizes))):
            raise ValueError("the active orbits must include every nonzero multiplicity")
        length = lcm(*(sizes[i] for i in active))
        coefficients.append(tuple(length * u // t for u, t in zip(row.multiplicities, sizes)))
        target.append(length * row.phase)
    equations = Matrix(coefficients).row_join(-modulus * eye(len(rows)))
    diagonal, left, right = smith_normal_decomp(equations, domain=ZZ)
    adjusted = left * Matrix(target)
    values = []
    for j in range(len(rows)):
        divisor = diagonal[j, j]
        if adjusted[j] % divisor:
            return None
        values.append(adjusted[j] // divisor)
    solution = right * Matrix((*values, *((0,) * len(sizes))))
    return tuple(int(x % modulus) for x in solution[:len(sizes)])


def _block_terms(sizes, phases, phase_order, root_order, degree):
    terms = []
    for u in simplex(len(sizes), degree):
        base = sum(a * phase * (root_order // (phase_order * t)) for a, t, phase in zip(u, sizes, phases))
        ambiguity = lcm(*(t for a, t in zip(u, sizes) if a))
        terms.extend((u, (base + j * (root_order // ambiguity)) % root_order) for j in range(ambiguity))
    return terms


def _rational_decoder(problem, frequencies, step_phase, root_order):
    """Test a generic flat using free frequency and torsion phase together."""
    field = problem.field
    count = len(frequencies)
    equations = {}
    for i, numerator in enumerate(problem.numerators):
        for j, (free, phase) in enumerate(frequencies):
            for a, c in problem.denominator.items():
                key = (i, _translate(free, a), (phase + step_phase(a)) % root_order)
                equations.setdefault(key, {})[(i + 1) * count + j] = c
            for a, c in numerator.items():
                key = (i, _translate(free, a), (phase + step_phase(a)) % root_order)
                equations.setdefault(key, {})[j] = -c
    matrix = DomainMatrix(dict(enumerate(equations.values())),
                          (len(equations), (len(problem.numerators) + 1) * count), field)
    return any(any(vector[:count]) for vector in matrix.nullspace().to_list())


def _norm_block_search(problem, sizes, phases, degree, phase_order, step_phases, lattice, polynomial):
    root_order = lcm(*(phase_order * t for t in sizes))
    terms = _block_terms(sizes, phases, phase_order, root_order, degree)
    monomials = tuple(dict.fromkeys(u for u, _ in terms))

    def step_phase(exponent):
        return sum(a * b for a, b in zip(exponent, step_phases)) * (root_order // phase_order) % root_order

    if polynomial:
        required = set().union(*problem.laurent) - {problem.zero}
        choices = {a: tuple(u for u, phase in terms if phase == step_phase(a)) for a in required}
    else:
        groups = {}
        for u, phase in terms:
            for a in problem.support:
                groups.setdefault((phase + step_phase(a)) % root_order, []).append((u, a))
        collisions = set()
        for group in groups.values():
            for (u, a), (v, b) in combinations(group, 2):
                if u != v:
                    row = tuple(x - y for x, y in zip(u, v))
                    target = tuple(y - x for x, y in zip(a, b))
                    collisions.add((row, target))

    stack = [()]
    visited = set()
    while stack:
        flat = stack.pop()
        if flat in visited:
            continue
        visited.add(flat)
        if _required(flat, sizes, lattice).index != 1:
            continue
        if polynomial:
            branches = None
            for exponent in sorted(choices):
                candidates = {_extend(flat, u, exponent) for u in choices[exponent]}
                if flat in candidates:
                    continue
                candidates.discard(None)
                if branches is None or len(candidates) < len(branches):
                    branches = candidates
                if not candidates:
                    break
            if branches is None:
                return True
        else:
            scalar = tuple(equation for _, row in flat for equation in _rows_for_collision(
                row[:len(sizes)], row[len(sizes):], problem.rank
            ))
            characters, free = _affine_characters(scalar, len(sizes), problem.rank)
            symbols = {u: next(iter(_register_table(characters, (u,), problem.rank, free))) for u in monomials}
            frequencies = tuple(dict.fromkeys((symbols[u], phase) for u, phase in terms))
            if _rational_decoder(problem, frequencies, step_phase, root_order):
                return True
            branches = {_extend(flat, row, target) for row, target in collisions}
            branches.discard(None)
            branches.discard(flat)
        stack.extend(sorted(branches - visited, reverse=True))
    return False


def norm_block_program(problem, degree, width, *, phase_order, step_phases, saturation=None, polynomial=False):
    """Decide existence using full norm-root blocks in a fixed field.

    The saturation basis and step phases are taken in one splitting of
    K* modulo roots of unity. For split steps this is exact for spectra
    with solvable common splitting group.
    """
    if min(degree, width) < 0 or phase_order < 1 or len(step_phases) != problem.rank:
        raise ValueError("invalid budget or step phases")
    if len(problem.group) != 1 or problem.rank != problem.support_rank:
        raise ValueError("use the split observable rational character space")
    lattice = _basis(saturation, problem.rank)
    if not problem.rank:
        return True
    if not degree or width < problem.rank or polynomial and problem.laurent is None:
        return False
    for sizes in _profiles(width):
        if len(sizes) < problem.rank:
            continue
        for phases in product(range(phase_order), repeat=len(sizes)):
            if _norm_block_search(problem, sizes, phases, degree, phase_order, step_phases, lattice, polynomial):
                return True
    return False


EDGES = tuple(combinations(range(5), 2))


def oriented_pairings():
    """The 15 signed products of two disjoint differences."""
    result = []
    for first, second in combinations(EDGES, 2):
        if set(first) & set(second):
            continue
        omitted, = set(range(5)) - {*first, *second}
        indices = (omitted, *first, *second)
        sign = (-1) ** sum(a > b for a, b in combinations(indices, 2))
        result.append((first, second, sign))
    return tuple(result)


def product_signature(pairings):
    edges = [edge for a, b, _ in pairings for edge in (a, b)]
    return prod(sign for _, _, sign in pairings), tuple(edges.count(edge) for edge in EDGES)


def quintic_certificate():
    x = Symbol("x")
    polynomial = x**5 - x - 1
    delta = int(discriminant(polynomial, x))
    assert delta == 2869 and factorint(delta) == {19: 1, 151: 1}
    assert sorted(p.as_poly().degree() for p, _ in factor_list(polynomial, modulus=2)[1]) == [2, 3]
    assert [p.as_poly().degree() for p, _ in factor_list(polynomial, modulus=3)[1]] == [5]
    pairings = oriented_pairings()
    assert len(pairings) == 15
    assert product_signature(pairings) == (-1, (3,) * 10)
    matches = [subset for subset in combinations(pairings, 5) if product_signature(subset)[1] == (1,) * 10]
    assert len(matches) == 6 and all(product_signature(m)[0] == 1 for m in matches)
    complement = tuple(pair for pair in pairings if pair not in matches[0])
    assert product_signature(complement) == (-1, (2,) * 10)
    assert norm_phases((15,), 2, (PhaseRow((10,), 1),)) is None
    print("x^5-x-1 has discriminant 2869=19*151 and factor degrees (2,3) mod 2 and (5) mod 3")
    print("all six Petersen matchings have product Delta. All 15 pairings give -Delta^3 and the complement gives -D")
    print("the size-15 orbit cannot be replaced by all roots of its adjusted norm at monomial degree 10")
    return pairings


def twist_certificate(pairings):
    prime = 1973
    roots = (57, 516, 782, 921, 1670)
    assert isprime(prime)
    assert all((pow(x, 5, prime) - x - 1) % prime == 0 for x in roots)
    lifts = tuple(x + prime * (-((x**5 - x - 1) // prime) * pow(5 * x**4 - 1, -1, prime) % prime)
                  for x in roots)
    assert all((pow(x, 5, prime**2) - x - 1) % prime**2 == 0 for x in lifts)

    def pair_value(pairing, arguments):
        (j, k), (l, m), sign = pairing
        return sign * (arguments[j] - arguments[k]) * (arguments[l] - arguments[m])

    shift = 1308
    residues = tuple((pair_value(pair, roots) + shift) % prime for pair in pairings)
    assert residues[0] == 0 and all(residues[1:])
    assert (pair_value(pairings[0], lifts) + shift) % prime**2 == 1279 * prime
    assert norm_phases((15, 15), 2, (PhaseRow((10, 10), 1),)) is None
    print("at the split prime 1973, eta=p_0+1308 has valuation one and its other 14 conjugates are units")
    print("the two twisted weights each require orbit size at least 15, yet 10 uses of each cannot match the sign after norm replacement")


def phase_checks():
    assert norm_phases((2, 3), 2, (PhaseRow((1, 1), 1), PhaseRow((0, 1), 1))) == (0, 1)
    # A ratio of two monomials can have zero total and still vary by a root.
    assert norm_phases((2,), 2, (PhaseRow((0,), 1, (0,)),)) == (0,)
    assert norm_phases((3,), 2, (PhaseRow((0,), 1, (0,)),)) is None
    # Two individually solvable modular equations may fail jointly.
    first = PhaseRow((1, 1), 0)
    second = PhaseRow((3, 1), 1)
    assert all(norm_phases((3, 3), 2, (row,)) is not None for row in (first, second))
    assert norm_phases((3, 3), 2, (first, second)) is None
    print("the simultaneous Smith phase test handles mixed sizes, zero totals in ratios and incompatible rows")


def fixed_field_checks():
    half = ((Fraction(1, 2),),)
    reading = PriceProblem((dict.fromkeys(((-1,), (1,), (3,)), 1),))
    assert norm_block_program(reading, 2, 2, phase_order=2, step_phases=(0,), saturation=half, polynomial=True)
    assert not norm_block_program(reading, 2, 2, phase_order=2, step_phases=(1,), saturation=half, polynomial=True)
    assert norm_block_program(reading, 2, 3, phase_order=2, step_phases=(1,), saturation=half, polynomial=True)
    assert not norm_block_program(reading, 2, 2, phase_order=6, step_phases=(1,), saturation=half, polynomial=True)
    assert norm_block_program(reading, 2, 2, phase_order=6, step_phases=(2,), saturation=half, polynomial=True)

    quotient = PriceProblem(({(2,): 1},), {(0,): 1, (1,): 1})
    assert not norm_block_program(quotient, 1, 1, phase_order=2, step_phases=(1,), saturation=half)
    assert norm_block_program(quotient, 2, 1, phase_order=2, step_phases=(1,), saturation=half)
    assert not norm_block_program(quotient, 2, 1, phase_order=2, step_phases=(1,), saturation=half, polynomial=True)
    print("the solvable fixed-field test distinguishes the two quadratic saturations of base two and checks a rational denominator")


if __name__ == "__main__":
    phase_checks()
    fixed_field_checks()
    twist_certificate(quintic_certificate())

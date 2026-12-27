"""Exact small field lists for split unit steps over Q, including signed bases.

The implementation follows the finite ratio menu and diagonal equations of
§32 of One Instruction. SymPy computes Smith forms and rational factors.
PARI computes the absolute fields of the tensor factors, retaining relative
factor degrees and multiplicities. Inputs use the observable rational
character coordinates, rational Laurent coefficients and signed rational
step coordinates. Any number field given by an irreducible Q-polynomial
can be used for base change.

For r registers and degree b there are at most M=binomial(r+b,b) monomials.
Rational menus are connected subsets in the (M-1)-step S-S difference ball,
up to translation, and have at most M positions. For l blocks and s menu
positions, at most binomial(l+b,b)^s monomial assignments are inspected per
block profile. A diagonal branch can have total field degree as large as
the product of its exponents. These finite searches are for small inputs.
"""

from ast import literal_eval
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import gcd, lcm, prod
from operator import index
from subprocess import run

from sympy import Matrix, Poly, QQ, Symbol, ZZ
from sympy.matrices.normalforms import smith_normal_decomp

from instruction_weights import prime_valuations, simplex
from orbit_price import PriceProblem
from saturated_steps import _profiles


X = Symbol("x")
RATIONAL = (Fraction(0), Fraction(1))


def _gp(script):
    process = run(("gp", "-fq"), input=script + "\n", text=True, capture_output=True, check=True)
    output = process.stdout.strip()
    if not output:
        raise RuntimeError(process.stderr.strip() or "PARI/GP returned no result")
    return literal_eval(output)


def _gp_polynomial(polynomial):
    # Only numeric coefficient tuples enter the GP command.
    return "+".join(f"({Fraction(c)})*x^{i}" for i, c in enumerate(polynomial) if c) or "0"


def _gp_coefficients(variable):
    return f"vector(poldegree({variable})+1,i,Str(polcoef({variable},i-1)))"


def _coefficients(polynomial):
    polynomial = Poly(polynomial, X, domain="QQ").monic()
    return tuple(map(Fraction, reversed(polynomial.all_coeffs())))


@cache
def _reduce_field(polynomial):
    if len(polynomial) == 2:
        return RATIONAL
    return tuple(map(Fraction, _gp(f"f=polredabs({_gp_polynomial(polynomial)}); print({_gp_coefficients('f')})")))


def number_field(polynomial):
    """Normalize an irreducible defining polynomial over Q."""
    defining = Poly(polynomial, X, domain="QQ")
    if defining.degree() < 1 or not defining.is_irreducible:
        raise ValueError("a number field needs an irreducible rational defining polynomial")
    return _reduce_field(_coefficients(defining))


@cache
def _factors(left, right):
    if left == RATIONAL:
        return (right,)
    if right == RATIONAL:
        return (left,)
    a, b = _gp_polynomial(left), _gp_polynomial(right)
    factors = _gp(f"v=polcompositum({a},{b}); print(vector(#v,j,f=v[j]; {_gp_coefficients('f')}))")
    result = tuple(_reduce_field(tuple(map(Fraction, polynomial))) for polynomial in factors)
    if sum(len(f) - 1 for f in result) != (len(left) - 1) * (len(right) - 1):
        raise ArithmeticError("PARI tensor factors do not have the expected total dimension")
    return result


def tensor_factors(left, right):
    """Return all field factors as Q-polynomials, retaining multiplicities."""
    return _factors(*sorted((left, right)))


@cache
def _embeds(small, large):
    if small == RATIONAL or small == large:
        return True
    if (len(large) - 1) % (len(small) - 1):
        return False
    a, b = _gp_polynomial(small), _gp_polynomial(large)
    return bool(_gp(f"print(nfisincl({a},{b},1)!=0)"))


def _minimal(fields):
    result = []
    for field in sorted(set(fields), key=lambda f: (len(f), f)):
        if not any(_embeds(other, field) for other in result):
            result.append(field)
    return tuple(result)


@dataclass(frozen=True)
class FieldList:
    fields: tuple

    @property
    def degree_generators(self):
        """Solvable realizations exist in exactly the multiples of these degrees."""
        result = []
        for degree in sorted({len(f) - 1 for f in self.fields}):
            if all(degree % previous for previous in result):
                result.append(degree)
        return tuple(result)

    def succeeds_over(self, base=RATIONAL):
        """Test whether a solvable-spectrum program exists over this field."""
        return any(_embeds(field, base) for field in self.fields)

    def relative_factor_degrees(self, base=RATIONAL):
        """List the K-degrees of the factors of each A tensor_Q K."""
        return tuple(tuple(sorted((len(factor) - 1) // (len(base) - 1)
                                  for factor in tensor_factors(field, base)))
                     for field in self.fields)

    def index_over(self, base=RATIONAL):
        """Gcd of all successful degrees over K, allowing arbitrary spectra."""
        return gcd(*(d for factors in self.relative_factor_degrees(base) for d in factors))


def diagonal_equations(rows, values):
    """Return the binomials z^d=c obtained by integral Smith operations.

    A None result means a zero row had a nontrivial transformed constant.
    Free variables require no field extension.
    """
    rows = tuple(tuple(map(index, row)) for row in rows)
    values = tuple(map(Fraction, values))
    if len(rows) != len(values) or any(not value for value in values):
        raise ValueError("supply a nonzero rational constant for each row")
    if not rows:
        return ()
    result = []
    for d, powers in _smith_rows(rows):
        c = prod(value**power for value, power in zip(values, powers))
        if not d and c != 1:
            return None
        if abs(d) > 1 and c != 1:
            result.append((abs(d), c if d > 0 else 1 / c))
    return tuple(sorted(set(result)))


@cache
def _smith_rows(rows):
    if not rows[0]:
        return tuple((0, tuple(int(i == j) for j in range(len(rows)))) for i in range(len(rows)))
    diagonal, left, _ = smith_normal_decomp(Matrix(rows), domain=ZZ)
    return tuple((int(diagonal[i, i]) if i < diagonal.cols else 0, tuple(map(int, left.row(i))))
                 for i in range(len(rows)))


def diagonal_prime_powers(rows, signed_powers, primes):
    """As above, with (sign bit, prime exponents) and RHS reduced modulo dth powers.

    Reducing only after the Smith row operations avoids constructing huge
    rational constants when the observation uses packed exponents.
    """
    rows = tuple(tuple(row) for row in rows)
    signed_powers = tuple(signed_powers)
    primes = tuple(primes)
    if len(rows) != len(signed_powers) or any(len(v) != len(primes) for _, v in signed_powers):
        raise ValueError("inconsistent prime-valuation matrix")
    result = []
    if not rows:
        return ()
    for d, powers in _smith_rows(rows):
        negative = sum(power * bit for power, (bit, _) in zip(powers, signed_powers)) % 2
        valuations = tuple(sum(power * v[j] for power, (_, v) in zip(powers, signed_powers))
                           for j in range(len(primes)))
        if not d:
            if negative or any(valuations):
                return None
        elif abs(d) > 1:
            if d < 0:
                valuations = tuple(-value for value in valuations)
            d = abs(d)
            c = (-1 if negative and not d % 2 else 1) * prod(p ** (v % d) for p, v in zip(primes, valuations))
            if c != 1:
                result.append((d, Fraction(c)))
    return tuple(sorted(set(result)))


@cache
def _root_fields(power, value):
    polynomial = Poly(X**power - value, X, domain="QQ")
    return _minimal(_reduce_field(_coefficients(factor)) for factor, _ in polynomial.factor_list()[1])


@cache
def _diagonal_fields(equations):
    fields = (RATIONAL,)
    for power, value in equations:
        fields = _minimal(factor for left in fields for right in _root_fields(power, value)
                          for factor in tensor_factors(left, right))
    return fields


def simultaneous_field_list(*lists):
    """Solve separate decoder problems over one common extension field."""
    fields = (RATIONAL,)
    for listed in lists:
        fields = _minimal(factor for left in fields for right in listed.fields
                          for factor in tensor_factors(left, right))
    return FieldList(fields)


def _subtract(left, right):
    return tuple(a - b for a, b in zip(left, right))


def _normalize_menu(points):
    first = min(points)
    return tuple(sorted(_subtract(point, first) for point in points))


def _contains_translate(points, menu):
    lookup = set(points)
    return any(all(tuple(a + b for a, b in zip(anchor, term)) in lookup for term in menu)
               for anchor in points)


def rational_menus(problem, max_positions):
    """Find minimal passing connected supports, up to translation."""
    differences = {_subtract(a, b) for a, b in combinations(problem.support, 2)}
    differences.update(tuple(-x for x in delta) for delta in tuple(differences))
    frontier = {(problem.zero,)}
    passing = []
    for size in range(1, max_positions + 1):
        next_frontier = set()
        for points in sorted(frontier):
            if any(_contains_translate(points, menu) for menu in passing):
                continue
            table = {tuple((a,) for a in exponent): (j,) for j, exponent in enumerate(points)}
            if problem._decoder(table, size, False) is not None:
                passing.append(points)
                continue
            if size < max_positions:
                for point in points:
                    for delta in differences:
                        new_point = tuple(a + b for a, b in zip(point, delta))
                        if new_point not in points:
                            next_frontier.add(_normalize_menu((*points, new_point)))
        frontier = next_frontier
    return tuple(passing)


def _assignment_equations(signs, valuations, menu, multiplicities, sizes, polynomial):
    rows, values = [], []
    if polynomial:
        pairs = ((u, (0,) * len(sizes), exponent) for u, exponent in zip(multiplicities, menu))
    else:
        pairs = ((u, v, _subtract(a, b)) for (u, a), (v, b) in combinations(zip(multiplicities, menu), 2))
    for u, v, exponent in pairs:
        m = lcm(*(t for t, x, y in zip(sizes, u, v) if x or y))
        rows.append(tuple(m * (x - y) // t for t, x, y in zip(sizes, u, v)))
        values.append((m * sum(a * s for a, s in zip(exponent, signs)) % 2,
                       tuple(m * sum(a * b for a, b in zip(exponent, vector)) for vector in valuations.values())))
    return diagonal_prime_powers(rows, values, valuations)


def solvable_field_list(problem, step, degree, width, *, polynomial=False):
    """Enumerate the subfields admitting a solvable spectrum for this problem."""
    step = tuple(map(Fraction, step))
    degree, width = index(degree), index(width)
    if min(degree, width) < 0 or len(step) != problem.rank or any(not x for x in step):
        raise ValueError("invalid degree, width or step coordinates")
    if problem.field != QQ or len(problem.group) != 1 or problem.support_rank != problem.rank:
        raise ValueError("use rational coefficients and split observable coordinates")
    rank = problem.rank
    if not rank:
        return FieldList((RATIONAL,))
    valuations = prime_valuations(tuple(abs(value) for value in step))
    if not valuations or Matrix(tuple(valuations.values())).rank() != rank:
        raise ValueError("the signed rational step must generate a dense orbit")
    signs = tuple(int(value < 0) for value in step)
    if not degree or width < rank or (polynomial and problem.laurent is None):
        return FieldList(())
    exponents = (set().union(*problem.laurent) if polynomial else set(problem.support)) - {problem.zero}
    if len(exponents) <= width:
        return FieldList((RATIONAL,))

    fields = ()
    seen = set()
    menus_by_length = {}
    # Padding by singleton blocks of value one gives a partition of width.
    for sizes in _profiles(width):
        length = len(sizes)
        if length < rank:
            continue
        monomials = simplex(length, degree)
        if polynomial:
            menus = (tuple(sorted(exponents)),)
            monomials = monomials[1:]
        else:
            if length not in menus_by_length:
                menus_by_length[length] = rational_menus(problem, len(monomials))
            menus = menus_by_length[length]
        for menu in menus:
            for multiplicities in permutations(monomials, len(menu)):
                equations = _assignment_equations(signs, valuations, menu, multiplicities, sizes, polynomial)
                if equations is None or equations in seen:
                    continue
                seen.add(equations)
                fields = _minimal((*fields, *_diagonal_fields(equations)))
                if fields == (RATIONAL,):
                    return FieldList(fields)
    return FieldList(fields)


def _replay():
    equations = diagonal_equations(((2, 0), (0, 3), (2, 3)), (-4, 2, -8))
    assert equations is not None
    assert diagonal_equations(((2, 0), (0, 3), (2, 3)), (-4, 2, -7)) is None
    branch = _diagonal_fields(equations)
    assert len(branch) == 1 and len(branch[0]) - 1 == 6
    # Independent exponent reduction handles the two signed constants
    # without ever constructing 2**(10**30).
    huge = 10**30
    reduced = diagonal_prime_powers(((2, 0), (0, 3)), ((1, (huge,)), (0, (huge,))), (2,))
    assert _diagonal_fields(reduced) == branch
    print("diagonal equations retain the sign, reject an inconsistent dependent row and reduce large prime powers exactly")

    reading = PriceProblem((dict.fromkeys(((-1,), (1,), (3,)), 1),))
    negative = solvable_field_list(reading, (-4,), 2, 2, polynomial=True)
    positive = solvable_field_list(reading, (2,), 2, 2, polynomial=True)
    gaussian = number_field(X**2 + 1)
    root_two = number_field(X**2 - 2)
    assert negative.fields == (gaussian,) and positive.fields == (root_two,)
    assert not negative.succeeds_over() and negative.succeeds_over(gaussian)
    assert not negative.succeeds_over(root_two) and negative.relative_factor_degrees(root_two) == ((2,),)
    assert negative.index_over() == 2 and negative.index_over(root_two) == 2
    combined = simultaneous_field_list(negative, positive)
    assert combined.fields == (number_field(X**4 + 1),)
    assert combined.degree_generators == (4,)
    assert combined.relative_factor_degrees(gaussian) == ((2, 2),)
    print("at width two the signed support over base -4 needs Q(i), and over base 2 needs Q(sqrt(2))")
    print("the two tasks simultaneously need Q(zeta_8), whose relative factors over Q(i) both have degree two")

    quotient = PriceProblem(({(2,): 1},), {(0,): 1, (1,): 1})
    assert rational_menus(quotient, 2) == ()
    assert rational_menus(quotient, 3) == (((0,), (1,), (2,)), ((0,), (2,), (3,)))
    assert solvable_field_list(quotient, (-4,), 1, 1).fields == ()
    assert solvable_field_list(quotient, (-4,), 2, 1).fields == (RATIONAL,)
    assert solvable_field_list(quotient, (-4,), 2, 1, polynomial=True).fields == ()
    assert solvable_field_list(reading, (-4,), 2, 2).fields == (RATIONAL,)
    print("the rational menu finds both the primitive support and its three-term alternative from multiplication by 1-z")

    cubic_support = PriceProblem((dict.fromkeys(((1,), (12,), (34,)), 1),))
    cubic = solvable_field_list(cubic_support, (2,), 3, 2, polynomial=True)
    cube_two = number_field(X**3 - 2)
    assert cubic.fields == (cube_two,)
    assert cubic.relative_factor_degrees(cube_two) == ((1, 2),) and cubic.index_over(cube_two) == 1
    assert cubic.relative_factor_degrees(gaussian) == ((3,),) and cubic.index_over(gaussian) == 3
    print("the cubic field tensors with itself into relative degrees one and two, but remains cubic over Q(i)")

    # These two column matrices exhaust the packed certificate of §27.4.
    # Only their finite field equations are replayed here; the section's
    # separate certificate avoids a large enumeration at degree twelve.
    support = Matrix(((1, 2, 1), (2, 4, 3), (4, 3, 0), (4, 6, 0), (5, 3, 4), (5, 4, 4)))
    packing = Matrix((1, 100001, 100001**2))
    matrices = (Matrix(((0, 1, -1), (0, 0, 2), (1, 0, 0))), Matrix(((0, 2, 1), (0, -1, 1), (1, 0, -2))))
    fields = _minimal(field for A in matrices for field in _diagonal_fields(
        diagonal_prime_powers((support * A).tolist(), [(0, (int(a),)) for a in support * packing], (2,))
    ))
    packed = FieldList(fields)
    assert fields == (root_two, cube_two) and packed.degree_generators == (2, 3)
    assert packed.index_over() == 1 and not packed.succeeds_over()
    assert packed.index_over(gaussian) == 1 and not packed.succeeds_over(gaussian)
    print("the two packed diagonal branches give Q(sqrt(2)) and Q(cuberoot(2)); their index is one")


if __name__ == "__main__":
    _replay()

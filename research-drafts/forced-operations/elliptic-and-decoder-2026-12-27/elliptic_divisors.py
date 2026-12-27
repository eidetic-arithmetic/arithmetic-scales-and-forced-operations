"""Exact denominator and cyclotomic checks for reordered elliptic windows.

The arithmetic examples use the fixed rational point P on y^2=x^3-2.
Primitive parts are computed by gcd, without a primality assumption.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm

import sympy as sp

from elliptic_windows import P, consecutive


@dataclass(frozen=True)
class DenominatorRecord:
    index: int
    denominator_root: int
    primitive_part: int

    @property
    def coefficient_divisor(self):
        return self.primitive_part**2


def _discard_shared(value, earlier):
    shared = gcd(value, earlier)
    while shared > 1:
        value //= shared
        shared = gcd(value, shared)
    return value


def denominator_records(last, point=P):
    """For each 1 <= n <= last, retain the prime powers new at index n."""
    if type(last) is not int or last < 0:
        raise ValueError("last index must be nonnegative")
    previous = 1
    output = []
    for n, (x, _) in enumerate(consecutive(1, last, point), 1):
        root = isqrt(x.denominator)
        if root * root != x.denominator:
            raise ArithmeticError("the x denominator is not a square")
        primitive = _discard_shared(root, previous)
        output.append(DenominatorRecord(n, root, primitive))
        previous *= root
    return tuple(output)


def relative_coefficient_divisors(indices, records):
    """Prime-power divisors forcing the coefficient at a maximal active index.

    Relative primitivity uses only the given earlier indices. Intervening
    multiples that are absent from the proposed relation need not be read.
    """
    indices = tuple(sorted(indices))
    if len(set(indices)) != len(indices):
        raise ValueError("distinct indices required")
    roots = {record.index: record.denominator_root for record in records}
    seen = 1
    result = {}
    for n in indices:
        root = roots[n]
        result[n] = _discard_shared(root, seen)**2
        seen *= root
    return result


def sorted_digit_bound(indices, records):
    """Digit alphabet size D for which differences with |c_i| < D cannot vanish."""
    divisors = relative_coefficient_divisors(indices, records)
    if not divisors:
        raise ValueError("at least one index required")
    return min(divisors.values())


def excludes_reorder(indices, coefficients, records):
    """Certify that the given integer relation cannot hold in any ordering."""
    indices, coefficients = tuple(indices), tuple(coefficients)
    if len(indices) != len(coefficients) or any(type(c) is not int for c in coefficients):
        raise ValueError("a coefficient is required for every index")
    nonzero = tuple(c for c in coefficients if c)
    if not nonzero:
        return False
    divisors = relative_coefficient_divisors(indices, records)
    possible_maxima = tuple(sorted(indices))[len(nonzero) - 1:]
    return all(all(c % divisors[n] for c in nonzero) for n in possible_maxima)


def centered_packing_bound(dimension, length, digits):
    """Exact sides of D**k <= (1+(D-1)*k)**t in the real Fourier span."""
    if (type(dimension) is not int or type(length) is not int or type(digits) is not int
            or dimension < 0 or length < 1 or digits < 2):
        raise ValueError("need nonnegative dimension, positive length and at least two digits")
    return digits**length, (1 + (digits - 1) * length)**dimension


def minimum_packing_dimension(length, digits):
    """Smallest dimension consistent with the centered packing inequality."""
    population, box = centered_packing_bound(1, length, digits)
    power, dimension = 1, 0
    while power < population:
        power *= box
        dimension += 1
    return dimension


def hasse_prime_bound(rank):
    """Integer lower bound for a good prime at which the apparition rank is n."""
    if type(rank) is not int or rank < 1:
        raise ValueError("the rank must be a positive integer")
    return max(2, rank + 1 - isqrt(4 * rank))


class FourierSupport:
    """A Galois-stable root-of-unity set specified by its orders."""

    def __init__(self, orders):
        self.orders = tuple(sorted(set(orders)))
        if not self.orders or any(type(n) is not int or n < 1 for n in self.orders):
            raise ValueError("a nonempty set of positive cyclotomic orders is required")
        self.variable = sp.Symbol("T")
        self.factors = {n: sp.Poly(sp.cyclotomic_poly(n, self.variable), self.variable, domain=sp.ZZ)
                        for n in self.orders}
        self.polynomial = sp.Poly(1, self.variable, domain=sp.ZZ)
        for factor in self.factors.values():
            self.polynomial *= factor
        self.dimension = self.polynomial.degree()
        self.period = lcm(*self.orders)
        self._modulus = tuple(int(self.polynomial.nth(i)) for i in range(self.dimension))
        self._powers = [(1,) + (0,) * (self.dimension - 1)]

    def evaluations(self, positions):
        """Integral vectors for the formal powers at the selected positions."""
        positions = tuple(positions)
        if any(type(i) is not int or i < 0 for i in positions):
            raise ValueError("positions must be nonnegative integers")
        residues = tuple(i % self.period for i in positions)
        for _ in range(len(self._powers), max(residues, default=-1) + 1):
            vector = self._powers[-1]
            self._powers.append(tuple((vector[j - 1] if j else 0) - vector[-1] * c
                                      for j, c in enumerate(self._modulus)))
        return tuple(self._powers[i] for i in residues)

    def relation(self, coefficients, positions=None):
        coefficients = tuple(coefficients)
        positions = range(len(coefficients)) if positions is None else tuple(positions)
        vectors = self.evaluations(positions)
        if len(vectors) != len(coefficients):
            raise ValueError("each position needs one coefficient")
        return not any(sum(a * x for a, x in zip(coefficients, column)) for column in zip(*vectors))

    def norms(self, coefficients, positions=None):
        """Exact norms of the corresponding value on every Galois orbit."""
        coefficients = tuple(coefficients)
        positions = tuple(range(len(coefficients)) if positions is None else positions)
        if len(positions) != len(coefficients):
            raise ValueError("each position needs one coefficient")
        self.evaluations(positions)
        if any(type(c) is not int for c in coefficients):
            raise ValueError("integral coefficients are required for integral norms")
        exponents = Counter()
        for n, c in zip(positions, coefficients):
            exponents[n % self.period] += c
        poly = sp.Poly.from_dict({(i,): c for i, c in exponents.items() if c}, self.variable, domain=sp.ZZ)
        return {d: int(factor.resultant(poly.rem(factor))) for d, factor in self.factors.items()}

    def bounded_relation(self, positions, coefficient_bound=1):
        """Find a nonzero bounded integer relation by meeting in the middle."""
        if type(coefficient_bound) is not int or coefficient_bound < 1:
            raise ValueError("the coefficient bound must be positive")
        vectors = self.evaluations(positions)
        size = len(vectors)
        cut = size // 2
        digits = range(-coefficient_bound, coefficient_bound + 1)
        zero = (0,) * self.dimension

        def sums(part):
            columns = tuple(zip(*part)) if part else ((),) * self.dimension
            for coefficients in product(digits, repeat=len(part)):
                value = tuple(sum(a * v for a, v in zip(coefficients, row)) for row in columns)
                yield value, coefficients

        left = {}
        for value, coeffs in sums(vectors[:cut]):
            if value == zero and any(coeffs):
                return (*coeffs, *((0,) * (size - cut)))
            left.setdefault(value, coeffs)
        for value, coeffs in sums(vectors[cut:]):
            opposite = tuple(-x for x in value)
            prior = left.get(opposite)
            if prior is not None and (any(prior) or any(coeffs)):
                return (*prior, *coeffs)
        return None

    def shortest_relation(self, stop, coefficient_bound=1):
        """Shortest bounded relation in a consecutive window through stop."""
        if type(stop) is not int or stop < 1 or type(coefficient_bound) is not int or coefficient_bound < 1:
            raise ValueError("positive stopping length and coefficient bound required")
        for length in range(self.dimension + 1, min(stop, self.period + 1) + 1):
            relation = self.bounded_relation(range(length), coefficient_bound)
            if relation is not None:
                return relation
        return None


def infer_recurrence_polynomial(samples, dimension):
    """Recover the annihilator from the first 2t exact rational samples.

    Here t is the minimal recurrence order. The leading Hankel is
    invertible even when there are nilpotent transients. A null vector
    would give a shorter relation whose output vanishes for t steps,
    and hence, by the order-t recurrence, for every step.
    """
    values = tuple(map(Fraction, samples))
    t = dimension
    if type(t) is not int or t < 1 or len(values) < 2 * t:
        raise ValueError("at least twice as many samples as frequencies are required")
    matrix = sp.Matrix([[values[i + j] for j in range(t)] for i in range(t)])
    rhs = -sp.Matrix(values[t:2 * t])
    if not matrix.det():
        raise ValueError("singular Hankel matrix at the proposed minimal dimension")
    solution = tuple(matrix.inv() * rhs) + (sp.Integer(1),)
    if any(sum(c * a for c, a in zip(solution, values[i:i + t + 1])) for i in range(len(values) - t)):
        raise ValueError("the recovered recurrence does not fit all samples")
    return tuple(Fraction(int(x.p), int(x.q)) for x in solution)


def ramanujan_sum(order, position):
    """Sum of the position-th powers of the primitive roots of this order."""
    return sum(int(d * sp.mobius(order // d)) for d in sp.divisors(gcd(order, position)))


def valuation(value, prime):
    """Additive p-valuation of a rational number, with None denoting infinity."""
    value = Fraction(value)
    if not value:
        return None
    if type(prime) is not int or not sp.isprime(prime):
        raise ValueError("a prime is required")
    a, b = value.numerator, value.denominator
    out = 0
    while a % prime == 0:
        a //= prime
        out += 1
    while b % prime == 0:
        b //= prime
        out -= 1
    return out


@dataclass(frozen=True)
class ValuationJump:
    before: int
    after: int
    old_valuation: int
    new_valuation: int
    pivot: int


def one_sided_jumps(samples, coefficients, prime, start, jumps):
    """Replay the strict-record argument for a rational recurrence.

    Coefficients are oriented as sum_j c_j*u_(i+j)=0. A jump is the
    first later position of strictly larger p-adic norm. The rightmost
    maximal-norm coefficient bounds how far the jump can occur.
    """
    samples = tuple(map(Fraction, samples))
    coefficients = tuple(map(Fraction, coefficients))
    t = len(coefficients) - 1
    if t < 1 or not coefficients[0] or not coefficients[-1]:
        raise ValueError("use a recurrence with both endpoints nonzero")
    if (type(prime) is not int or not sp.isprime(prime) or type(start) is not int or not t <= start < len(samples)
            or type(jumps) is not int or jumps < 0):
        raise ValueError("provide a prime, a start with t predecessors, and a nonnegative number of jumps")
    if any(sum(c * x for c, x in zip(coefficients, samples[i:i + t + 1]))
           for i in range(len(samples) - t)):
        raise ValueError("the sample sequence does not satisfy the recurrence")
    coefficient_vals = tuple(valuation(c, prime) for c in coefficients)
    best = min(v for v in coefficient_vals if v is not None)
    pivot = max(i for i, v in enumerate(coefficient_vals) if v == best)
    vals = tuple(valuation(x, prime) for x in samples)
    if vals[start] is None or any(v is not None and v <= vals[start] for v in vals[start - t:start]):
        raise ValueError("the starting norm must strictly exceed all t predecessors")
    result = []
    for _ in range(jumps):
        end = start + t - pivot
        if end >= len(samples):
            raise ValueError("the given window ends before the full forcing interval")
        following = next((j for j in range(start + 1, end + 1)
                          if vals[j] is not None and vals[j] < vals[start]), None)
        if following is None:
            raise ArithmeticError("the pivot term would be the unique term of largest p-adic norm")
        result.append(ValuationJump(start, following, vals[start], vals[following], pivot))
        start = following
    return tuple(result)

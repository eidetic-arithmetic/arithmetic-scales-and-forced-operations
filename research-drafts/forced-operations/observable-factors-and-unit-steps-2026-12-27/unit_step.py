"""Exact scalar polynomial unit-step arithmetic at geometric minimum width.

The observation is a Laurent sum with coefficient one on a primitive
integer support. The base of the orbit is 2. The decoder is one polynomial
of the given total degree, with the same affine update at every unit step.

At minimum width the chosen monomial rows have full column rank and the
weights are distinct. The relations on eigenvalues then force each one's
valuation at 2 to be its weight and every conjugate to have the same
valuation. Each eigenvalue therefore belongs to the field of the code.
Taking its norm shows that each weight denominator divides the field
degree. Conversely the pure radical with the common denominator as its
degree supplies all the eigenvalues, and extensions of it preserve the
construction. No injectivity of the entire degree simplex is needed.
"""

from dataclasses import dataclass
from math import gcd, lcm
from operator import index

from instruction_weights import minimum_weights, monomial_fibers


@dataclass(frozen=True)
class UnitStepCover:
    """A weight tuple and a decoder monomial for each exponent in support order."""

    weights: tuple
    monomials: tuple

    @property
    def denominator(self):
        return lcm(*(weight.denominator for weight in self.weights))

    @property
    def radical_powers(self):
        """Eigenvalue exponents in the base 2**(1 / denominator)."""
        degree = self.denominator
        return tuple(int(degree * weight) for weight in self.weights)

    @property
    def decoder(self):
        return dict.fromkeys(self.monomials, 1)


@dataclass(frozen=True)
class UnitStepAnalysis:
    support: tuple
    degree: int
    width: int
    covers: tuple

    @property
    def field_degree_generators(self):
        """Successful field degrees are exactly multiples of these integers."""
        denominators = sorted({cover.denominator for cover in self.covers})
        generators = []
        for q in denominators:
            if all(q % d for d in generators):
                generators.append(q)
        return tuple(generators)

    @property
    def minimum_field_degree(self):
        return self.field_degree_generators[0]

    def cover_for_degree(self, field_degree):
        """Give a witness for some field of that degree, if one exists."""
        field_degree = index(field_degree)
        if field_degree < 1:
            raise ValueError("field degree must be positive")
        return next((cover for cover in self.covers if field_degree % cover.denominator == 0), None)


def analyze_unit_step(exponents, degree):
    """Return all optimal weight tuples and the successful field degrees."""
    support = tuple(sorted({index(exponent) for exponent in exponents}))
    degree = index(degree)
    if gcd(*support) != 1:
        raise ValueError("the nonconstant support must generate Z")
    width, tuples = minimum_weights(((exponent,) for exponent in support), degree)
    covers = []
    for weights in tuples:
        fibers = monomial_fibers(weights, degree)
        monomials = tuple(fibers[(exponent,)][0] for exponent in support)
        covers.append(UnitStepCover(tuple(weight for weight, in weights), monomials))
    return UnitStepAnalysis(support, degree, width, tuple(covers))

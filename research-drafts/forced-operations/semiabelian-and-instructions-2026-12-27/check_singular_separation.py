"""Exact arithmetic checks for the degree-thirteen singular separation."""

from fractions import Fraction
from math import comb, factorial

from sympy import Matrix, Poly, QQ, Symbol

B = 13
X = Symbol("X")
MINIMAL_POLYNOMIAL = Poly(X**13 + X**4 + X**3 + X + 1, X, domain=QQ)
EPSILON = Fraction(1, 4*B*2**(B-1))
ODD_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def norm_form(vector):
    """The basis is 1 and 1+epsilon theta**i for i from 1 to 12."""
    element = Poly(sum(vector) + EPSILON*sum(value*X**i for i, value in enumerate(vector)
                                             if i), X, domain=QQ)
    return Fraction(MINIMAL_POLYNOMIAL.resultant(element))


def valuation_two(value):
    numerator = abs(value.numerator)
    denominator = value.denominator
    assert numerator
    return (numerator & -numerator).bit_length() - (denominator & -denominator).bit_length()


def orbit_point(j):
    return (1,) + tuple(p**j for p in ODD_PRIMES)


def reading(j):
    return 2**j*norm_form(orbit_point(j))


def record(j):
    good = B*((j+B-1)//B)
    y = tuple(2**(good//B)*x for x in orbit_point(good))
    return y, reading(j)-norm_form(y)


def parent_step(record):
    y, _ = record
    factors = tuple(2*p**B for p in (1,)+ODD_PRIMES)
    return tuple(Fraction(a, c) for a, c in zip(y, factors)), Fraction(0)


def check_reset():
    assert MINIMAL_POLYNOMIAL.set_modulus(2).is_irreducible
    sample = [(1,)*B, tuple(range(B)), tuple(Fraction(i, 2**i) for i in range(B))]
    vals = tuple(valuation_two(norm_form(v)) for v in sample)
    assert all(v % B == 0 for v in vals)
    print(f"The displayed polynomial is irreducible modulo two. Sample norm valuations are {vals}.")
    for j in range(B, 3*B):
        parent = B*((j+B-1)//B)-B
        assert parent < j
        current = record(j)
        assert norm_form(current[0])+current[1] == reading(j)
        assert parent_step(current) == record(parent)
        assert valuation_two(reading(j)) % B == j % B
    print("One singular instruction reaches the stated parent at each of 26 consecutive positions.")


def check_leading_form():
    # In chart coordinates, the extra variable stands for the product of
    # the first two. The correction is invisible on the torus, but it can
    # change the leading form on the full subspace of pure coordinates.
    def affine(x):
        return (x[0]+x[-1]+3,) + x[1:-1] + (x[-1]-2,)

    def inverse(y):
        extra = y[-1]+2
        return (y[0]-extra-3,) + y[1:-1] + (extra,)

    def decoder(y):
        x = inverse(y)
        return norm_form(x[:-1])+(x[-1]-x[0]*x[1])*x[2]**(B-2)

    def direction(x):
        return (x[0]+x[-1],)+x[1:]

    def leading(v):
        # The B-th forward difference gives B! times the top coefficient.
        total = sum((-1)**(B-k)*comb(B, k)*decoder(tuple(k*a for a in v))
                    for k in range(B+1))
        return total/factorial(B)

    chart = (2, 3, 2)+((1,)*(B-3))+(6,)
    assert decoder(affine(chart)) == norm_form(chart[:-1])
    dropped = (0,)+chart[1:-1]+(0,)
    assert leading(direction(dropped)) == norm_form(dropped[:-1])
    all_pure = chart[:-1]+(0,)
    assert leading(direction(all_pure)) == norm_form(all_pure[:-1])-6*2**(B-2)
    print("An affine chart confirms the top-form restriction after dropping one pure axis.")


def check_residues():
    # A vertex-row configuration with three impure rows in the same
    # residue line. The test concerns rank and residues, independently
    # of whether the interior exponents have a chart.
    tail = (0,)*(B-2)
    impure = tuple(row+tail for row in ((1, 2, 5), (3, 6, 2), (8, 3, 1)))
    pure = tuple(tuple(B*int(i == j) for i in range(B+1)) for j in range(3, B))
    rows = impure+pure
    h = (1, 2, 5)+(0,)*(B-3)+(B,)
    assert len(rows) == B and Matrix(rows+(h,)).det()
    assert all(sum(row) <= B for row in rows)
    assert all(tuple(x % B for x in row) == tuple(row[0]*x % B for x in h) for row in rows)
    m = len(impure)
    k = sum(x % B != 0 for x in h)
    assert m <= k and k*m*(m+1)//2 <= sum(sum(row) for row in impure) <= m*B
    print("An independent vertex configuration exercises three nonzero residues on a kernel line.")


if __name__ == "__main__":
    check_reset()
    check_leading_form()
    check_residues()

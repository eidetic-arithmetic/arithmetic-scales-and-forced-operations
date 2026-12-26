"""Exact checks for forced-frames.tex, with no large number fields constructed.

The trace example uses the split coordinate functions on the affine group,
where averaging is literal summation. The general division and balancing
arguments are in the paper. See guard_check.py for the guarded products.
"""

from fractions import Fraction
from itertools import product
from math import comb

from uniform_slack_check import rank


def trace_example(a):
    """An n by n identity is the average of translates of a rank-one error."""
    n = 2**a + 1
    # An embedding indexed by c^i g^k evaluates c f at (i+2^k,k)
    # and g f at (i,k+1). The following residual is fixed by g.
    steps = [pow(2, k, n) for k in range(2*a)]
    weights = [n - 1 - 2*j for j in range(n)]  # numerator over 2n

    def error(i, column):
        return n * int(i == column)

    def primitive(i, k, column):
        step = steps[k % (2*a)]
        return sum(weights[j] * (error((i+j*step) % n, column) - 1)
                   for j in range(n))

    for i in range(n):
        columns = [{j: error(i, j)} for j in range(n)]
        assert rank(columns) == 1
        for k, step in enumerate(steps):
            for j in range(n):
                y = primitive(i, k, j)
                successor = (i + step) % n
                assert y - primitive(successor, k, j) == 2*n*(error(i, j)-1)
                assert y == primitive(i, k+1, j) + primitive(successor, k+1, j)
                assert sum(error((i+t*step) % n, j) for t in range(n)) == n
    assert rank([{i: 1} for i in range(n)]) == n
    print(f"Trace: rank one averages to rank {n}, both witness equations checked")


def dimensions():
    counts = [33, 34, 36, 40, 48]
    widths = [46, 8, 8, 6, 6]
    assert sum(counts) == 191
    assert sum(x*y for x, y in zip(counts, widths)) == 2606 < 3000
    options = product(*(range(1 + min(w, 191//c)) for w, c in zip(widths, counts)))
    solutions = [a for a in options if sum(x*y for x, y in zip(a, counts)) == 191]
    assert solutions == [(1, 1, 1, 1, 1)]
    assert 46 + 1 < 48  # Last block and unit of uncertainty.
    assert 48 * (3000 + 191) + 3 < 200_000
    assert 48 * (3000 * 150_000 + 2606) + 46 + 1 < 3 * 10**10
    print("Only one choice of the five right dimensions", solutions[0])


def constants():
    patches = comb(8, 2)
    eps = Fraction(1, 10**5)
    kappa = Fraction(1, 10**3)
    assert 2 / (kappa**2 / 2 - 2*patches*eps**2) <= 5 * 10**6
    ops = 6 * patches
    k = 192
    assert ops + 2 + 6 + 8 + 1 + 1 + 1 <= k
    graph = 15 + 24*(k-1) + 48*k**2
    assert graph <= 2 * 10**6
    splitting = 200_000 * 36*k
    assert splitting + 36*k <= 2 * 10**9
    rounding = splitting + 5*10**6 * ops * 2*10**9
    assert rounding <= 2 * 10**18
    remaining = rounding + max(36*k, graph+2)
    assert remaining <= 3 * 10**18
    loss = graph + 2*k*(rounding + 3*remaining)
    assert loss <= 5 * 10**21
    N_over_R = 2*k * 6*10**10
    assert N_over_R < 24 * 10**12
    assert Fraction(1, 3584 * N_over_R) > Fraction(1, 10**17)
    assert Fraction(N_over_R * loss, 10**42) < Fraction(1, 3584*32)
    assert Fraction(1, 8) + Fraction(1, 32) < Fraction(1, 4)
    assert Fraction(15, 16)*Fraction(7, 8) - Fraction(1, 32) > Fraction(3, 4)
    print(f"Distance multiplier <= {loss}, constants and both thresholds pass")


if __name__ == "__main__":
    for exponent in (2, 3, 4):
        trace_example(exponent)
    dimensions()
    constants()

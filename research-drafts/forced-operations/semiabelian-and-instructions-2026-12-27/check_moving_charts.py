"""Exact certificates for the moving-chart searches."""

from fractions import Fraction
from math import gcd, lcm, prod

from moving_chart_arithmetic import fits_integral_three, monomial_projection
from moving_chart_search import fits_three, frontier_rank_three, has_common_zero_order, moving_support, prove_cubic_three_finite
from instruction_weights import minimum_weights


def arithmetic_data(scale):
    gamma = (-2*scale-1, -4*scale-1, 4*scale-1)
    seed = (-scale-2, -2*scale+2, 2*scale-1)
    projection = monomial_projection(gamma, 6)
    fibers = {a//2: tuple(us) for a, us in projection.items() if a % 2 == 0}
    support = []
    for a, us in fibers.items():
        values = {sum(i*j for i, j in zip(seed, u)) for u in us}
        if a in values or len(values) >= 2:
            support.append(a)
    return gamma, seed, fibers, tuple(sorted(support))


def compact_candidates():
    for scale in range(2, 24):
        gamma, seed, fibers, support = arithmetic_data(scale)
        if gcd(*support) != 1 or fits_integral_three(support, 6):
            continue
        trimmed = list(support)
        for a in support:
            remainder = tuple(x for x in trimmed if x != a)
            if gcd(*remainder) == 1 and not fits_integral_three(remainder, 6):
                trimmed = list(remainder)
        yield scale, gamma, seed, fibers, tuple(trimmed)


def explicit_decoder(seed, fibers, support):
    polynomial = {}
    two = Fraction(2)
    for a in support:
        read = {sum(i*j for i,j in zip(seed,u)): u for u in fibers[a]}
        if a in read:
            polynomial[read[a]] = Fraction(1)
            continue
        left,right = sorted(read)[:2]
        c = (two**a-two**right)/(two**left-two**right)
        polynomial[read[left]] = c
        polynomial[read[right]] = 1-c
    return polynomial


def replay_polynomial(scale, gamma, seed, fibers, support):
    polynomial = explicit_decoder(seed, fibers, support)
    assert all(sum(u) <= 6 for u in polynomial)
    two = Fraction(2)
    step = tuple(two**(-x) for x in gamma)

    def record(j):
        n, t = divmod(j,2)
        return tuple(two**(n*g+t*s) for g,s in zip(gamma,seed))

    for j in range(2, 8):
        y = record(j)
        assert tuple(a*b for a,b in zip(y,step)) == record(j-2)
        assert sum(c * prod(x**i for x,i in zip(y,u)) for u,c in polynomial.items()) == (
            sum(two**(j*a) for a in support)
        )
    width, weights = minimum_weights(tuple((a,) for a in support), 6)
    orders = {lcm(*(x.denominator for x, in beta)) for beta in weights}
    assert width == 3 and min(orders) >= 2
    print(f"M={scale}, gamma={gamma}/2, seed={seed}, support={support}")
    print(f"geometric width {width}, {len(weights)} minimum tuples, orders {sorted(orders)}")
    print(f"one decoder with {len(polynomial)} nonzero monomials, exact replay at j=2 through 7")
    for a in support:
        print(a, tuple((u,sum(i*j for i,j in zip(seed,u))) for u in fibers[a]))


def obstruction_to_single_projection():
    beta = ((0,1),(1,0),(1,-1),(-1,1))
    vals = ((1,0),(0,1),(-1,0),(0,-1))
    support = moving_support(beta, vals, 3)
    assert set(support) == {(1,0),(0,1),(1,1),(2,-1),(-1,2)}
    assert not has_common_zero_order(support)
    width, _ = minimum_weights(support, 3)
    assert width == 3 and fits_three(tuple(support),3)
    print("rank-two moving curve: no common monomial zero order, but true degree-three width is three")
    print("  support", tuple(sorted(support)))


if __name__ == "__main__":
    scale, gamma, seed, fibers, support = next(compact_candidates())
    assert scale == 10 and support == (-83, -73, -53, -42, -3, 8, 77)
    replay_polynomial(scale, gamma, seed, fibers, support)
    obstruction_to_single_projection()
    assert not frontier_rank_three(2)
    prove_cubic_three_finite()

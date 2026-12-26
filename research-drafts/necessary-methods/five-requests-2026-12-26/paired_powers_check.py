"""Exact small ranks, parity compression and budget checks for paired-powers.md."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

from uniform_slack_check import bounds_check, monomials, packing_check, rank


def require(condition):
    if not condition:
        raise ArithmeticError("paired powers")


def columns(weights, degree):
    m = len(weights)
    power = {(0,) * m: 1}
    for j in range(9):
        if j % 2 == 0:
            for b in range(degree - j + 1):
                if b % 10 > 1:
                    continue
                for tail in monomials(m - 1, degree - j - b):
                    yield {(-(b + shift[0]),) + tuple(a + c for a, c in zip(tail, shift[1:])): v
                           for shift, v in power.items()}
        nxt = defaultdict(int)
        for exponent, c in power.items():
            for i, w in enumerate(weights):
                if w:
                    nxt[exponent[:i] + (exponent[i]+1,) + exponent[i+1:]] += w*c
        power = nxt


def test_ranks():
    count = 0
    for m in range(2, 5):
        weights = [(a,) + (1,)*(m-2) + (-2,) for a in (0, 3)]
        for L in range(8, 22):
            M = comb(L+m-1, m-1)
            for w in weights:
                data = list(columns(w, L))
                require(len(data) == M)
                want = M if w[0] else sum(comb(L-b+m-2, m-2) for b in range(L+1)
                                          if b % 10 < 2)
                require(rank(data) == want)
                count += 1
    return count


def test_flattening():
    for v in (2, 3, 4):
        for k in range(2, 7):
            ix = list(monomials(v, k-1))
            require(len(ix) == comb(v+k-2, k-1))
            entries = {a[:i]+(1+a[i],)+a[i+1:] for a in ix for i in range(v)}
            require(entries == set(monomials(v, k)))
    for k in (2, 4, 6):
        for x in product((-1, 0, 1), repeat=2):
            u = [[y*x[0]**a*x[1]**b for a, b in monomials(2, k-1)] for y in x]
            packing_check(u)


def main():
    require(__debug__)
    require(94+7 == 101 and 14*101**2+2 < 150000)
    require(bounds_check() < Fraction(1, 64))
    require(Fraction(1, 5)+Fraction(1, 64)+Fraction(1, 32) < Fraction(1, 4))
    for m in range(2, 20):
        L = 128*m
        M = comb(L+m-1, m-1)
        a0 = sum(comb(L-b+m-2, m-2) for b in range(L+1) if b % 10 < 2)
        require(32*a0 < 7*M)
        for d in range(1, 20):
            for a in range(1, d+1):
                i = d-(d-a) % 2
                require(i in (d, d-1) and i >= a and not (i-a) % 2)
                require(all(2*(4*d-i*j)+2*i*j == 8*d for j in range(5)))
    test_flattening()
    print(test_ranks(), "exact probe ranks passed, including incomplete last groups")


if __name__ == "__main__":
    main()

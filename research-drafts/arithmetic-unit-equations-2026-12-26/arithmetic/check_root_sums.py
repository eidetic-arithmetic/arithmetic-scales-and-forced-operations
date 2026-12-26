#!/usr/bin/env python3
"""Exact finite checks for root-sums.tex, using only the standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def indices(primes, border):
    return tuple(product(*(range(1, p+border) for p in primes)))


def columns(primes):
    """Every root in the product basis, with p indexing the root 1."""
    return tuple(tuple(prod(-1 if x == p else int(i == x)
                            for i, x, p in zip(row, col, primes))
                       for row in indices(primes, 0)) for col in indices(primes, 1))


def factors(primes):
    """G = U diag(d) U^T in rational arithmetic, U unit lower triangular."""
    rows = indices(primes, 0)
    d = [prod(Q(j+1, j) for j in row) for row in rows]

    def entry(i, j):
        return 0 if i < j else (1 if i == j else Q(1, j+1))

    U = [[prod(entry(i, j) for i, j in zip(row, col))
          for col in rows] for row in rows]
    return U, d


def predictors():
    checked = 0
    for primes in ((), (2,), (3,), (5,), (7,), (2, 3), (3, 5), (3, 7),
                   (2, 3, 5), (2, 3, 7), (5, 7), (3, 5, 7), (2, 3, 5, 7)):
        cols = columns(primes)
        U, d = factors(primes)
        n = len(d)
        assert prod(d) == prod(p**(n//(p-1)) for p in primes)
        for i, j in product(range(n), repeat=2):
            assert U[i][i] == 1 and (i >= j or U[i][j] == 0)
            actual = sum(c[i]*c[j] for c in cols)
            specified = sum(u*v*t for u, v, t in zip(U[i], U[j], d) if u*v)
            assert actual == specified
            checked += 1
    print("Triangular covariance entries", checked)


def add(a, b):
    return tuple(v+w for v, w in zip(a, b))


def mul(a, t):
    return tuple(v*t for v in a)


def linear(cols, x):
    return tuple(sum(v*w for v, w in zip(row, x)) for row in zip(*cols))


def new_prime():
    """Predict from differences and earlier coordinates of the last slice."""
    checked = 0
    for old, p, B in (((3,), 5, 2), ((3,), 2, 4), ((5,), 2, 2)):
        cols = columns(old)
        U, d = factors(old)
        n = len(d)
        width = len(cols)
        mean = linear(cols, [Q(B-1, 2)]*width)
        error_sums = [0]*n
        for z in product(range(B), repeat=width*p):
            X = [linear(cols, z[i*width:(i+1)*width]) for i in range(p)]
            D = [add(x, mul(X[-1], -1)) for x in X[:-1]]
            correction = tuple(-Q(sum(y), p) for y in zip(*D))
            error = []
            for i in range(n):
                predicted = correction[i]+mean[i]+sum(a*b for a,b in zip(U[i], error))
                error.append(X[-1][i]-predicted)
                error_sums[i] += error[-1]**2
            checked += 1
        assert error_sums == [B**(width*p)*Q(B*B-1,12*p)*x for x in d]
    print("Difference predictions", checked)


def representatives():
    outputs = checked = 0
    for primes, B, L in (((2,3), 7, 2), ((5,), 6, 2), ((2,5), 3, 1)):
        cols = columns(primes)
        reps = {}
        for z in product(range(B), repeat=len(cols)):
            reps.setdefault(linear(cols, z), z)
        outputs += len(reps)
        supports = {tuple(c for c,i in zip(cols,z) if L <= i < B-L) for z in reps.values()}
        for support in supports:
            for coeff in product(range(-L,L+1), repeat=len(support)):
                assert any(linear(support, coeff)) == any(coeff)
                checked += 1
    print("Box outputs and interior tests", outputs, checked)


def overlap():
    """Averaged translated overlap, with exact level sets."""
    for primes, B in (((2,3), 8), ((3,5), 2)):
        cols = columns(primes)
        counts = Counter({(0,)*len(cols[0]):1})
        for c in cols:
            new = Counter()
            for z, mult in counts.items():
                for i in range(B):
                    new[add(z,mul(c,i))] += mult
            counts = new
        total = sum(counts.values())
        assert total == B**len(cols)
        overlaps = [sum(min(w, counts[add(z,c)]) for z,w in counts.items()) for c in cols]
        assert all(B*v >= (B-1)*total for v in overlaps)
        for h in sorted(set(counts.values())):
            S = {z for z,w in counts.items() if w >= h}
            edges = sum(add(z,c) in S for z in S for c in cols)
            if B*edges >= len(cols)*(B-1)*len(S):
                break
        assert B*edges >= len(cols)*(B-1)*len(S)
        print("Threshold order, points, directed edges", len(cols), len(S), edges)


def two_covers():
    """A translated cube in Q(zeta_11), with 1 omitted from the basis."""
    p = 11
    m = 8

    def reduce(v):
        return tuple(v[i]-v[0] for i in range(1,p))

    def divide(v, power, sign):
        return reduce([sign*v[(j+power)%p] for j in range(p)])

    one = reduce([1]+[0]*(p-1))
    rows = set()
    for bits in product((0,1), repeat=m):
        a = [7, *bits, 0, 0]
        for i in range(1,m+1):
            b = list(a)
            b[i] ^= 1
            sign = a[i]-b[i]
            x = divide(a,i,sign)
            y = divide(b,i,-sign)
            assert any(x) and any(y) and add(x,y) == one
            rows.add(x)
    assert len(rows) == m*2**m
    print("Translated cube rows", len(rows))


if __name__ == "__main__":
    predictors()
    new_prime()
    representatives()
    overlap()
    two_covers()

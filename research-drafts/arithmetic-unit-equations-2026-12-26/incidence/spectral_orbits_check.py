#!/usr/bin/env python3
"""Exact finite examples for spectral-orbits.tex."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, prod


def check_metric():
    """A rational representation of F_2^2 with its four characters.

    The columns of the 4 by 2 matrix Q are the basis of the test
    plane. Squared 2-minors give the Cauchy--Binet weights. The
    diagonal entries of the scaled projection are the probabilities
    of visiting the respective coordinates under these weights.
    """
    indices = range(4)
    pairs = list(combinations(indices, 2))
    weights = tuple((a, b) for a, b in product(range(2), repeat=2) if a or b)
    checked = flags = 0
    for rows in product(weights, repeat=4):
        minors = {(i, j): (rows[i][0]*rows[j][1]-rows[i][1]*rows[j][0])**2
                  for i, j in pairs}
        bases = [p for p, c in minors.items() if c]
        # Every coordinate subspace indexed by S meets the plane in
        # dimension min |S intersect I| over bases I.
        if not bases or any(2*min(len(set(I) & set(S)) for I in bases) > h
                            for h in range(5) for S in combinations(indices, h)):
            continue
        for perm in permutations(indices):
            assert any(all(2*len(set(I) & set(perm[:h])) <= h for h in range(5))
                       for I in bases)
            flags += 1
        for diag in product([1, 4, 16, 64], repeat=4):
            terms = {I: prod(diag[i] for i in I) for I in bases}
            marg = [Fraction(sum(terms[I] for I in bases if i in I),
                             sum(terms.values())) for i in indices]
            if max(marg) <= Fraction(2, 3):
                break
        else:
            raise AssertionError(rows)
        assert sum(marg) == 2

        # mu has Fourier coefficient 1/4 on all nontrivial characters.
        mu = [7, 3, 3, 3]
        nu = [sum(mu[g]*mu[g ^ a] for g in indices) for a in indices]
        loss = 0
        for a in indices:
            sides = [[i for i in indices if (i & a).bit_count() % 2 == bit]
                     for bit in range(2)]
            # The sum of the plane and its translate splits into
            # its projections to the two eigenspaces.
            dimsum = sum(max(len(set(I) & set(S)) for I in bases) for S in sides)
            loss += nu[a]*(dimsum-2)
        assert 4*loss >= 2*sum(nu)
        checked += 1
    return checked, flags


def clifford(x, y):
    """Real Clifford algebra with e_i^2=1, in the subset basis."""
    z = {}
    for i, a in x.items():
        for j, b in y.items():
            inversions = sum((j & ((1 << t)-1)).bit_count()
                             for t in range(i.bit_length()) if i >> t & 1)
            z[i ^ j] = z.get(i ^ j, 0)+(-1)**inversions*a*b
    return {i: a for i, a in z.items() if a}


def check_lifts():
    def transposition(i, j):
        # This is sqrt(2) times the unit lift.
        return {1 << i: 1, 1 << j: -1}
    matrices = []
    for i in range(0, 16, 4):
        u = clifford(transposition(i, i+1), transposition(i+2, i+3))
        v = clifford(transposition(i, i+2), transposition(i+1, i+3))
        matrices.append((u, v))
    tested = 0
    for i, (u, v) in enumerate(matrices):
        assert clifford(u, u) == clifford(v, v) == {0: -4}
        assert clifford(u, v) == {a: -b for a, b in clifford(v, u).items()}
        tested += 1
        for x, y in matrices[:i]:
            for t, s in product([x, y], [u, v]):
                assert clifford(t, s) == clifford(s, t)
                tested += 1
    return tested


def check_torsion():
    """Four separately moving torsion primes. Every line to kill
    must vanish at one recorded shift. Work with lists of length
    three, allowing repetitions and different witnesses."""
    primes = [3, 5, 7, 11]
    order = prod(primes)
    masks = [1 << i for i in range(4)]
    supports = [3, 12, 15]

    def sign(x, g):
        return (-1)**(x & g).bit_count()

    def multiplier(x, shifts):
        return prod(1-sign(x, g) for g in shifts)

    checked = 0
    separated = []
    for i, label in enumerate(masks):
        first = None
        for shifts in product(range(16), repeat=3):
            if multiplier(label, shifts) == 0:
                continue
            kill = supports + [m for m in masks if m != label]
            if any(multiplier(m, shifts) for m in kill):
                continue
            exponent = sum((order//p)*multiplier(m, shifts)
                           for p, m in zip(primes, masks)) % order
            assert order//gcd(exponent, order) == primes[i]
            if first is None:
                first = exponent
            checked += 1
        assert first is not None
        separated.append(first)
    conjugate_tuples = {tuple(g*x % order for x in separated)
                        for g in range(order) if gcd(g, order) == 1}
    assert len(conjugate_tuples) == prod(p-1 for p in primes)
    return checked, len(conjugate_tuples)


def rank_mod(vectors, p):
    basis = {}
    for vector in vectors:
        v = vector[:]
        for i in range(len(v)):
            if not v[i] % p:
                continue
            if i in basis:
                v = [(a-v[i]*b) % p for a, b in zip(v, basis[i])]
            else:
                basis[i] = [x*pow(v[i], -1, p) % p for x in v]
                break
    return len(basis)


def check_labels():
    # All subsets of C_4 x C_3, working in a splitting field F_13.
    p = 13
    roots = [5, 3]
    orders = [4, 3]
    units = [[a for a in range(q) if gcd(a, q) == 1] for q in orders]
    for r, q, u in zip(roots, orders, units):
        assert pow(r, q, p) == 1 and all(pow(r, i, p) != 1 for i in range(1, q))
        assert {sum(w) % q for h in range(4) for w in product(u, repeat=h)} == set(range(q))
    vectors = [[1]+[pow(roots[i], h*g[i], p)
                     for i in range(2) for h in units[i]]
               for g in product(range(4), range(3))]
    tested = 0
    for mask in range(1, 1 << 12):
        chosen = [v for i, v in enumerate(vectors) if mask >> i & 1]
        a = rank_mod(chosen, p)
        assert len(chosen) <= comb(a+3*len(orders), a)
        tested += 1
    return tested


if __name__ == "__main__":
    print("scaled planes and invariant flags", check_metric())
    print("double-cover lift relations", check_lifts())
    print("torsion isolators and joint labels", check_torsion())
    print("abelian samples", check_labels())

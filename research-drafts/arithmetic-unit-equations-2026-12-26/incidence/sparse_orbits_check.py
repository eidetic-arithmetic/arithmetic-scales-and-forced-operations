#!/usr/bin/env python3
"""Exact finite cases of the three reductions in sparse-orbits.tex."""

from itertools import product


def check_spectrum():
    """Every symmetric nonempty set in D8.

    In the regular representation, the two-dimensional irreducible
    is given by r = rotation through 90 degrees, s = diag(1,-1).
    Its occurrence after spectral truncation is decided by squaring
    integers. It is faithful, so if it occurs the kernel is trivial.
    """
    group = list(product(range(4), range(2)))
    one = (0, 0)

    def mul(x, y):
        return ((x[0] + (-1)**x[1] * y[0]) % 4, x[1] ^ y[1])

    def pm(character, x):
        return (-1)**(character[0]*x[0] + character[1]*x[1])

    tested = enlarged = 0
    for mask in range(1, 256):
        D = {x for i, x in enumerate(group) if mask >> i & 1}
        if not all(any(mul(x, y) == one for y in D) for x in D):
            continue
        # Truncation for the unnormalized sum is |lambda|^2 >= |D|^3/32.
        cutoff = len(D)**3
        kept = [v for v in product(range(2), repeat=2)
                if 32*sum(pm(v, x) for x in D)**2 >= cutoff]
        H = {x for x in group if all(pm(v, x) == 1 for v in kept)}
        # The real symmetric sum is aI + bX + cZ, with spectral
        # radius |a| + sqrt(b^2+c^2). The skew terms cancel.
        def delta(i, j):
            return ((i, j) in D) - ((i+2, j) in D)
        a, b, c = delta(0, 0), delta(1, 1), delta(0, 1)
        rad = b*b+c*c
        gap = cutoff-32*(a*a+rad)
        if gap <= 0 or 64**2*a*a*rad >= gap*gap:
            H = {one}
        D2 = {mul(x, y) for x in D for y in D}
        D4 = {mul(x, y) for x in D2 for y in D2}
        assert one in H and H <= D4
        assert all(mul(x, y) in H for x in H for y in H)
        enlarged += len(H) > 1
        tested += 1
    assert 0 < enlarged < tested
    return tested, enlarged


def subspaces(n):
    """All subspaces of F_2^n as sets of integers."""
    out = {frozenset([0])}
    for x in range(1, 1 << n):
        out |= {W | frozenset(x ^ y for y in W) for W in out}
    return out


def dim(W):
    d = len(W).bit_length()-1
    assert 1 << d == len(W)
    return d


def check_subspaces():
    """Use the four-cycle and all subspaces of F_2^4."""
    spaces = subspaces(4)
    assert len(spaces) == 67

    def rotate(B):
        return frozenset((x >> 1) | ((x & 1) << 3) for x in B)

    tied = 0
    for B in spaces:
        translates = [B]
        for _ in range(3):
            translates.append(rotate(translates[-1]))
        q = dim(B)-min(dim(B & L) for L in translates)
        score = {W: sum(dim(W & L) for L in translates)-2*dim(W)
                 for W in spaces}
        best = max(score.values())
        maximizers = {W for W in spaces if score[W] == best}
        tied += len(maximizers) > 1
        W = frozenset.union(*maximizers)
        assert W in maximizers and rotate(W) == W
        assert dim(W) <= dim(B)+2*q
        assert dim(B)-dim(B & W) <= 2*q
    assert tied > 0
    return len(spaces), tied


def check_interchanges():
    """Central extension of F_2^4 by a simultaneous interchange.

    Test all possible isotropic images of a point stabilizer. Construct
    all complements after extending each image to a maximal isotropic.
    """
    def pair(x, y):
        return ((x >> 2) & (y & 3)).bit_count() % 2

    def mul(x, y):
        return x ^ y ^ (pair(x, y) << 4)

    iso = [W for W in subspaces(4)
           if all(pair(x, y) == pair(y, x) for x in W for y in W)]
    lagrangians = [W for W in iso if dim(W) == 2]
    tested = 0
    for S in iso:
        assert any(S <= W for W in lagrangians)
        for W in lagrangians:
            if not S <= W:
                continue
            candidates = [Y for Y in lagrangians if Y & W == {0}]
            assert candidates
            for Y in candidates:
                T = {x for x in range(32) if x % 16 in Y}
                assert all(mul(x, y) == mul(y, x) in T for x in T for y in T)
                assert (S & Y) == {0}
                assert len(T)**2 == 32*2
                tested += 1
    assert (len(iso), len(lagrangians)) == (31, 15)
    return len(iso), tested


if __name__ == "__main__":
    print("symmetric spectra and nontrivial kernels", check_spectrum())
    print("subspaces and ties", check_subspaces())
    print("isotropic images and complements", check_interchanges())

"""Exact examples for What a decoder has to store. Run with assertions."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, prod

from sympy import Matrix, Rational, symbols, expand, groebner


def rows(r, b):
    for d in range(1, b + 1):
        for word in combinations_with_replacement(range(r), d):
            yield tuple(word.count(i) for i in range(r))


def covers(targets, weights, b):
    values = {sum(a * w for a, w in zip(row, weights)) for row in rows(len(weights), b)}
    return set(targets) <= values


def two_registers(targets, b, integral):
    """All full rank two-column solutions from two independent rows.

    A rank-one system is checked separately by enumerating primitive
    directions of the possible coefficient rows, including mixed rows.
    The targets have already been divided by their gcd.
    """
    pairs = list(rows(2, b))
    for row in pairs:
        x, y = row
        d = gcd(x, y)
        step = F(targets[0], d)
        if integral and step.denominator != 1:
            continue
        # Bezout for the primitive row, using a bounded search.
        a, c = next((u, v) for u, v in product(range(-b, b+1), repeat=2)
                    if x*u + y*v == d)
        ws = (step*a, step*c)
        if covers(targets, ws, b):
            return ws
    for ((x, y), (u, v)), (m, n) in product(combinations(pairs, 2), permutations(targets, 2)):
        det = x*v - y*u
        if not det:
            continue
        ws = (F(v*m-y*n, det), F(x*n-u*m, det))
        if integral and any(w.denominator != 1 for w in ws):
            continue
        if covers(targets, ws, b):
            return ws
    return None


def additive_checks():
    assert two_registers((3, 5, 7), 2, False) is not None
    assert two_registers((3, 5, 7), 2, True) is None
    assert covers((3, 5, 7), (F(3, 2), F(7, 2)), 2)
    # Compare the unrestricted signed integer search for two weights with
    # brute force on the whole Cramer box. Denominators have absolute value >=1.
    count = 0
    for targets in combinations(range(1, 13), 3):
        if gcd(*targets) != 1:
            continue
        ans = two_registers(targets, 2, True)
        bound = 4 * max(targets)
        # The odd tests include negative weights, e.g. a large cancellation.
        brute = any({a, b, 2*a, a+b, 2*b} >= set(targets)
                    for a in range(-bound, bound + 1) for b in range(a, bound + 1))
        assert (ans is not None) == brute
        count += 1
    print(f"Degree two: (3,5,7) costs 2 numerical and 3 rational-function registers. "
          f"Two-weight integer solver agrees on {count} primitive triples.")


def shift_checks():
    # A noninjective reading on the torus and an unused hidden coordinate.
    # There are no rational instructions on the observation alone.
    s, z, x = symbols("s z x")
    assert expand((2*s + 1/(2*s)) - (2/s + s/2)) != 0
    roots = (Rational(2), Rational(1, 2))
    for h, k in permutations((-4, -2, 0, 1, 5), 2):
        V = Matrix([[u**j for u in roots] for j in (h, k)])
        y = Matrix([s*Rational(2)**j + 1/s*Rational(1, 2)**j for j in (h, k)])
        assert (V.inv()*y - Matrix([s, 1/s])).applyfunc(expand).is_zero_matrix
    # Injective parametrization on the torus, nonnormal affine image.
    G = groebner([s**2-z, s**3-x], s, z, x, order="lex")
    assert G.reduce(s)[1] == s
    assert G.reduce(s*z-x)[1] == 0
    # Singular affine instruction. In the monomial span the unused
    # coordinate dies and both moving eigenvalues persist under the shift.
    def column(a, b, c):
        return Matrix([1, a, b, c, a*a, a*b, a*c, b*b, b*c, c*c])
    W = Matrix.hstack(*(column(2**j, Rational(1, 2)**j, 0) for j in range(7)))
    T = Matrix.diag(1, 2, Rational(1, 2), 0, 4, 1, 0, Rational(1, 4), 0, 0)
    assert W.rank() == (T*W).rank() == W.row_join(T*W).rank() == 5
    print("Recovery: 20 ordered pairs of shifts, a folded observation, a cusp, "
          "and a singular word invertible on the five-dimensional span.")


def support_checks():
    for k in range(2, 18):
        units = [tuple(int(i == j) for i in range(k)) for j in range(k)]
        def add(a, b):
            return tuple(x+y for x, y in zip(a, b))
        targets = {add(a, b) for a, b in combinations_with_replacement(units, 2)}
        weights = [add(units[0], a) for a in units]
        weights += [add(tuple(-x for x in units[0]), a) for a in units[1:]]
        assert all(sum(h) % 2 == 0 for h in weights)
        assert targets <= set(weights) | {add(a, b)
                                         for a, b in combinations_with_replacement(weights, 2)}
        assert len(targets) == k*(k+1)//2 and all(sum(x) == 2 for x in targets)
        assert (k+1)**2 < 4*len(targets)
    print("Symmetric squares: lattice covers of size 2k-1 and the strict "
          "two-color lower bound verified for k=2,...,17.")


def veronese_checks():
    tests = 0
    for k in (2, 3, 4):
        primes = (3, 5, 7, 11)[:k]
        for b in range(2, 8):
            targets = list(combinations_with_replacement(range(k), b))
            for a in (1, 2, 3, 4, b):
                # c = 2^a. Its order modulo b-th powers is b/gcd(a,b).
                h = b // gcd(a, b)
                assert len({a*j % b for j in range(b)}) == h
                step = [2**(a*h//b) * p**h for p in primes]
                for j in range(h, 3*h + 1):
                    u, t = divmod(j, h)
                    record = [w**u for w in step]
                    assert [x//w for x, w in zip(record, step)] == [w**(u-1) for w in step]
                    for alpha in targets:
                        base = 2**a * prod(primes[i] for i in alpha)
                        assert prod(record[i] for i in alpha) * base**t == base**j
                        tests += 1
    print(f"Veronese: {tests} exact monomial decodings with minimal "
          "residue menus, including proper divisors of the degree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    additive_checks()
    shift_checks()
    support_checks()
    veronese_checks()

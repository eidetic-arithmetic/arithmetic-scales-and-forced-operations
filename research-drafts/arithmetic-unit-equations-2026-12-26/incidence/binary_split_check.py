"""Finite checks for binary-split.tex. Python 3.10+, standard library."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def parity(x, y):
    return (x & y).bit_count() & 1


def basis_indices(columns):
    pivots = {}
    for i, x in enumerate(columns):
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                yield i
                break
            x ^= pivots[j]


def rank(columns):
    return sum(1 for _ in basis_indices(columns))


def coordinate_masks(basis):
    labels = {0: 0}
    for i, x in enumerate(basis):
        labels.update({v ^ x: m | (1 << i) for v, m in labels.items()})
    return labels


def check_pencil():
    counts = [0, 0, 0]
    # All nonempty subsets of the fifteen nonzero forms.
    for mask in range(1, 1 << 15):
        forms = [i + 1 for i in range(15) if mask >> i & 1]
        basis = [forms[i] for i in basis_indices(forms)]
        d = len(basis)
        labels = coordinate_masks(basis)
        cols = [labels[x] for x in forms if x not in basis]
        maximum = 0
        for a in range(1 << d):
            left = [labels[x] for x in forms if not parity(a, labels[x])]
            right = [labels[x] for x in forms if parity(a, labels[x])]
            # Each column of diag(B(a)) M + M diag(T(a)).
            pencil = [(a & x) ^ (parity(a, x) * x) for x in cols]
            inc = rank(left) + rank(right) - d
            assert rank(pencil) == inc
            maximum = max(maximum, inc)
            counts[0] += 1
        assert 8 * maximum >= rank(cols)
        counts[1] += 1
        counts[2] += maximum > 0
    return tuple(counts)


def check_popular(points, m):
    n = 1 << m
    counts = [0] * n
    for x in points:
        for y in points:
            counts[x ^ y] += 1
    size = len(points)
    good = [a for a, z in enumerate(counts) if 8 * n * z >= size**2]
    allowed = {a ^ b for a in good for b in good}
    # |hat f| >= rho^(3/2)/2 with the normalizations cleared.
    heavy = []
    for u in range(n):
        num = sum(1 - 2 * parity(u, x) for x in points)
        if 4 * n * num**2 >= size**3:
            heavy.append(u)
    assert len(heavy) * size**2 <= 4 * n**2
    for h in range(n):
        if all(not parity(h, u) for u in heavy):
            assert h in allowed
    return len(good) < sum(z > 0 for z in counts)


def check_designs():
    def monomial(v):
        return sum(1 << a for a in range(16) if a & v == v)

    tests = [[monomial(v) for v in range(16) if v.bit_count() <= k]
             for k in range(1, 5)]
    counts = [0] * 4
    for mask in range(1, 1 << 16):
        for k, rows in enumerate(tests, 1):
            if any(parity(r, mask) for r in rows):
                break
            dim = rank(x for x in range(16) if mask >> x & 1)
            assert 8**(k - 1) * mask.bit_count() >= 9**(k - 1) * dim
            counts[k - 1] += 1
    return counts


def inverse(matrix):
    n = len(matrix)
    a = [[Fraction(x) for x in row] +
         [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        q = next(i for i in range(j, n) if a[i][j])
        a[j], a[q] = a[q], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def lattice(forms, m):
    # Select a binary monomial basis of the least possible degree.
    n = 1 << m
    ordered = sorted(range(n), key=int.bit_count)
    masks = [sum((u & v == v) << i for i, u in enumerate(forms))
             for v in ordered]
    mons = [ordered[i] for i in basis_indices(masks)]
    assert len(mons) == len(forms)
    k = mons[-1].bit_count()
    dual = inverse([[int(u & v == v) for v in mons] for u in forms])
    for j, u0 in enumerate(forms):
        weights = [0] * n
        for i, v in enumerate(mons):
            # Denominators divide the odd determinant. Invert modulo n.
            c = dual[i][j]
            assert c.denominator % 2
            z = c.numerator * pow(c.denominator, -1, n) % n
            for a in range(n):
                if a & v == a:
                    weights[a] += z * (-1)**a.bit_count() * 2**(k - v.bit_count())
        # Correct by the full Walsh sums to obtain equality in Z.
        for u in forms:
            err = sum(z * (1 - 2 * parity(a, u)) for a, z in enumerate(weights))
            err -= (u == u0) * 2**k
            assert err % n == 0
            for a in range(n):
                weights[a] -= (err // n) * (1 - 2 * parity(a, u))
        for u in forms:
            assert sum(z * (1 - 2 * parity(a, u)) for a, z in enumerate(weights)) \
                == (u == u0) * 2**k
    return k


def check_pairs():
    # Encoding on an 8-bit ambient space. Four singleton characters,
    # one alias pair and two forms killed by the adaptive mask.
    m = 8
    forms = [1, 2, 4, 8, 16, 16 ^ 32, 32, 64, 64 ^ 128]
    # Restrict to the zero side of h=64, then remove the nonsingletons
    # and the constant by the difference with shift h=15.
    h = 64
    k = 15
    tested = 0
    for a in range(1 << m):
        for i, j in combinations([1, 2, 4, 8], 2):
            weights = {}
            for t, w in [(i, 1), (j, -1)]:
                for b in [0, h]:
                    for c in [0, k]:
                        g = a ^ t ^ b ^ c
                        weights[g] = weights.get(g, 0) + w * (1 if c == 0 else -1)
            assert sum(map(abs, weights.values())) == 8
            for u in [0] + forms:
                val = sum(z * (1 - 2 * parity(g, u)) for g, z in weights.items())
                assert abs(val) == (8 if u in (i, j) else 0)
            tested += 1
    return tested




def prime_rank(vectors, p):
    pivots = {}
    for vector in vectors:
        x = list(vector)
        for j, z in enumerate(x):
            z %= p
            if z:
                if j not in pivots:
                    pivots[j] = [t * pow(z, -1, p) % p for t in x]
                    break
                x[:] = [(u - z * v) % p for u, v in zip(x, pivots[j])]
    return len(pivots)


def check_noise(p, d, rng):
    # Weight 3(p-1) on zero, 1 on each nonzero value.
    universe = list(product(range(p), repeat=d))
    weight = lambda x: (3 * (p - 1))**x.count(0)
    norm = (4 * (p - 1))**d
    assert sum(map(weight, universe)) == norm

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % p

    for j in range(1, d + 1):
        probs = [0] * p
        for h in universe:
            probs[sum(h[:j]) % p] += weight(h)
        eta = 3 * p - 4
        assert p * probs[0] == norm + (p - 1) * eta**j * (4*(p-1))**(d-j)
        assert len(set(probs[1:])) == 1
        if j >= 2:
            assert 8 * max(probs) <= 5 * norm

    for _ in range(16):
        a = rng.sample(universe, rng.randrange(1, len(universe)))
        mass = sum(weight(tuple((z-w) % p for z, w in zip(x, y)))
                   for x in a for y in a)
        assert len(universe) * mass >= norm * len(a)**2

    basis = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    reps = [x for x in universe if next((z for z in x if z), 0) == 1]
    nonbasis = [x for x in reps if x not in basis]
    counts = [0, 0]

    def part(h, extra):
        ids = [i for i, z in enumerate(h) if not z]
        return prime_rank([[x[i] for i in ids] for x in extra if dot(h, x)], p)

    for _ in range(32):
        extra = rng.sample(nonbasis, rng.randrange(1, len(nonbasis) + 1))
        values = {a: part(a, extra) for a in universe}
        for a, r in values.items():
            full = prime_rank([x for x in basis + extra if dot(x, a)], p)
            assert full == d - a.count(0) + r
            counts[0] += 1
        for _ in range(64):
            h, a = rng.sample(universe, 2)
            b = tuple((x + z) % p for x, z in zip(a, h))
            ids = [i for i, z in enumerate(a) if not z and not h[i]]
            common = [[x[i] for i in ids] for x in extra if dot(h, x)]
            assert prime_rank(common, p) <= values[a] + values[b]
            counts[1] += 1
    return tuple(counts)


def check_weights():
    for q in range(2, 50001):
        cost = 0
        phi = n = q
        p = 2
        while p * p <= n:
            if n % p == 0:
                phi = (phi // p) * (p-1)
                while n % p == 0:
                    n //= p
                    cost += p
            p += 1
        if n > 1:
            phi = (phi // n) * (n-1)
            cost += n
        assert cost <= 2 * (phi + 1)
    return q-1


if __name__ == "__main__":
    rng = Random(739117)
    print("rank identities, form sets, positive splits:", check_pencil())
    print("nonempty even sets by degree:", check_designs())
    examples = [set(range(128)) | {128, 129}]
    for _ in range(20):
        examples.append(set(rng.sample(range(512), rng.randint(1, 240))))
    print("popular-difference examples, strict cutoffs:", len(examples),
          sum(check_popular(a, 9) for a in examples))
    samples = [list(range(1, 1 << k)) for k in range(1, 6)]
    for _ in range(20):
        samples.append(rng.sample(range(1, 32), rng.randint(1, 28)))
    print("integer extractions, degrees:", sum(map(len, samples)),
          [lattice(f, 5) for f in samples])
    print("local pair extractions:", check_pairs())

    print("prime rank and common-row inequalities:",
          [check_noise(p, d, rng) for p, d in [(2, 5), (3, 4), (5, 3)]])
    print("prime-weight costs:", check_weights())

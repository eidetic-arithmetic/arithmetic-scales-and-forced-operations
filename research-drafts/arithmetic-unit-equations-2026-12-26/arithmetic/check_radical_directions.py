"""Exact finite checks for radical-directions.tex."""

from collections import Counter
from itertools import product
from math import gcd, prod
from random import Random


def units(t):
    return [h for h in range(t) if gcd(h, t) == 1]


def expand(t, domain, generator, a, old):
    """Extend a crossed homomorphism by one proposed generator value."""
    new = {}
    power, value = 1, 0
    while True:
        for h in domain:
            new[h * power % t] = (value + power * old[h]) % t
        value = (value + power * a) % t
        power = power * generator % t
        if power in old:
            return new if value == old[power] else None


def cocycles(t, subgroup, old):
    if len(old) == len(subgroup):
        yield old
        return
    generator = next(h for h in subgroup if h not in old)
    for a in range(t):
        if any(((h - 1) * a - (generator - 1) * b) % t
               for h, b in old.items()):
            continue
        new = expand(t, tuple(old), generator, a, old)
        if new is not None:
            yield from cocycles(t, subgroup, new)


def check_cross():
    total = full_order = lifted = 0
    for t in range(2, 51):
        for exponent, upper in [(1, 2), (2, 24)]:
            subgroup = sorted({pow(h, exponent, t) for h in units(t)})
            a = min(subgroup, key=lambda h: gcd(h - 1, t))
            g = gcd(a - 1, t)
            assert g <= upper and upper % g == 0
            extension = [h for h in units(t * g) if h % t in subgroup]
            for f in cocycles(t, subgroup, {1: 0}):
                total += 1
                assert all(f[h * j % t] == (f[h] + h * f[j]) % t
                           for h in subgroup for j in subgroup)
                if gcd(t, *f.values()) != 1:
                    continue
                full_order += 1
                beta = (pow((a - 1) // g, -1, t // g) * f[a]) % (t // g)
                assert all((g * f[h] - (h - 1) * beta) % t == 0 for h in subgroup)
                n = t * g // gcd(t * g, beta)
                assert n * g >= t and (t * g) % n == 0
                lam = {h: (g * f[h % t] - (h - 1) * beta) % (t * g)
                       for h in extension}
                assert all(value % t == 0 for value in lam.values())
                kernel = {h for h in extension if lam[h] == 0}
                assert len(extension) == len(kernel) * len(set(lam.values()))
                assert len(extension) <= g * len(kernel)
                for h in extension:
                    assert all(lam[h * j % (t * g)] == lam[h] for j in kernel)
                    lifted += 1
                # Check the index inequality on reduction to the conductor.
                im = {h % n for h in kernel}
                assert len(units(n)) * len(kernel) <= len(units(t * g)) * len(im)
    return total, full_order, lifted


def check_quadratic():
    count = 0
    for p in range(5, 201, 4):
        if len(units(p)) != p - 1:
            continue
        squares = {a * a % p for a in range(1, p)}
        chi = [0] + [1 if a in squares else -1 for a in range(1, p)]
        # The coefficient vector of the squared Gauss-sum magnitude
        # is (p-1, -1, ..., -1), hence evaluates to p.
        corr = [sum(chi[a] * chi[(a - h) % p] for a in range(p))
                for h in range(p)]
        assert corr == [p - 1] + [-1] * (p - 1)
        for b in range(1, p):
            vals = [2 * b * (a - 1) + (p if chi[a] < 0 else 0)
                    for a in range(1, p)]
            assert gcd(2 * p, *vals) == 1
            count += 1
    return count


def check_product(points):
    # Exponentiate the inequality sum H(X_i|X_{-i}) <= log |V|.
    multiplicity = 1
    for i in range(len(points[0])):
        sizes = Counter(x[:i] + x[i + 1:] for x in points)
        multiplicity *= prod(m ** m for m in sizes.values())
    assert multiplicity <= len(points) ** len(points)


def product_tests():
    tested = 0
    cube = list(product(range(2), repeat=3))
    for mask in range(1, 1 << len(cube)):
        check_product([x for i, x in enumerate(cube) if (mask >> i) & 1])
        tested += 1
    rng = Random(11701)
    for shape in [(2, 3, 4), (5, 5, 2, 2), (2,) * 8]:
        box = list(product(*(range(x) for x in shape)))
        for _ in range(500):
            check_product(rng.sample(box, rng.randint(1, len(box))))
            tested += 1
    return tested


if __name__ == "__main__":
    print("Cocycles, full order, lifted arguments", *check_cross())
    print("Sharp quadratic twists", check_quadratic())
    print("Cartesian sets", product_tests())

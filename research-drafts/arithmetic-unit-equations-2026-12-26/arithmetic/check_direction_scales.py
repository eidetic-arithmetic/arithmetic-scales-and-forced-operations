"""Exact arithmetic checks for Direction sets with few height scales."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm, prod


ONE = (Fraction(1), Fraction(0))


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def conjugate(z):
    a, b = z
    return a, -b


def gaussian_power(z, exponent):
    result = ONE
    for _ in range(exponent):
        result = multiply(result, z)
    return result


def denominator(z):
    return lcm(*(coordinate.denominator for coordinate in z))


def prime_support(value):
    primes = set()
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            primes.add(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        primes.add(value)
    return primes


def support_among(value, primes):
    support = set()
    for prime in primes:
        if value % prime == 0:
            support.add(prime)
            while value % prime == 0:
                value //= prime
    assert value == 1
    return support


def gaussian_prime_data(count):
    result = []
    p = 5
    while len(result) < count:
        if prime_support(p) == {p}:
            for a in range(1, isqrt(p) + 1):
                b = isqrt(p - a * a)
                if a * a + b * b == p:
                    result.append((p, a, b))
                    break
        p += 4
    return result


def bit(x, j):
    return (x & j).bit_count() % 2


def check_gaussian_code(r):
    data = gaussian_prime_data(2**r)
    largest = data[-2][0]
    odd_primes = {p for p, _, _ in data[:-1]}
    powered_primes = []
    generators = []
    for p, a, b in data[:-1]:
        exponent, power = 1, p
        while power < largest:
            exponent += 1
            power *= p
        assert largest <= power < largest**2
        powered_primes.append(power)
        generator = (Fraction(a * a - b * b, p), Fraction(2 * a * b, p))
        generators.append(gaussian_power(generator, exponent))

    directions = []
    for x in range(2**r):
        u = ONE
        for j, generator in enumerate(generators, start=1):
            if bit(x, j):
                u = multiply(u, generator)
        assert multiply(u, conjugate(u)) == ONE
        directions.append(u)
    assert len(set(directions)) == 2**r

    per_centre = [set() for _ in directions]
    ratio_denominators = []
    for x, y in combinations(range(2**r), 2):
        changed = [j for j in range(1, 2**r) if bit(x, j) != bit(y, j)]
        assert len(changed) == 2 ** (r - 1)
        observed = denominator(multiply(directions[x], conjugate(directions[y])))
        assert observed == prod(powered_primes[j - 1] for j in changed)
        support = support_among(observed, odd_primes)
        per_centre[x].update(support)
        per_centre[y].update(support)
        ratio_denominators.append(observed)
    assert all(support == odd_primes for support in per_centre)
    low, high = min(ratio_denominators), max(ratio_denominators)
    assert low**2 > high  # h_min > h_max/2, since h = log(denominator)/2.
    assert 2 * prod(odd_primes) <= low**2  # Includes ramification at 2.

    p, a, b = data[-1]
    extra = (Fraction(a * a - b * b, p), Fraction(2 * a * b, p))
    rotations = [conjugate(u) for u in directions]
    rotations.extend(multiply(extra, rotation) for rotation in rotations.copy())
    for rotation in rotations:
        sizes = [len(support_among(denominator(multiply(rotation, u)), odd_primes | {p}))
                 for u in directions]
        assert sum(size < 2 ** (r - 2) for size in sizes) <= 1
    return len(ratio_denominators), len(rotations)


def rational_height_base(z):
    return max(abs(z.numerator), z.denominator)


def rational_ratio_support(u, v):
    ratio = u / v
    return prime_support(abs(ratio.numerator)) | prime_support(ratio.denominator)


def check_rational_covers():
    labels = tuple(Fraction(3**e) for e in (0, 1, 32, 33)) + (Fraction(-1),)
    exponents = {i for i in range(34)
                 if any(rational_height_base(u / v) == 3**i for u, v in combinations(labels, 2))}
    occupied = {j for j in range(7)
                if any(64 < 2 ** (j + 1) * e and 2**j * e <= 64 for e in exponents)}
    assert exponents == {0, 1, 31, 32, 33}
    assert occupied == {0, 1, 6}

    labels = tuple(map(Fraction, (1, 2, 3)))
    for centre in labels:
        assert all(rational_height_base(label / centre) <= 3 for label in labels)
        assert set.union(*(rational_ratio_support(label, centre) for label in labels)) == {2, 3}
    # Radius log(3) and M=1 require two sublists, since 2*3 > 3.
    assert prod(rational_ratio_support(labels[0], labels[1])) <= 3
    assert prod(rational_ratio_support(labels[2], labels[2])) == 1
    assert prod({2, 3}) > 3


def subset_sums(increments):
    sums = {0}
    for increment in increments:
        sums |= {total + increment for total in sums}
    return sums


def check_walks():
    vertices = range(11)
    start, length = 5, 3
    retained = {(start,)}
    for _ in range(length):
        extended = set()
        for walk in retained:
            increments = tuple(v - u for u, v in zip(walk, walk[1:]))
            forbidden = {-total for total in subset_sums(increments)}
            for target in vertices:
                if target - walk[-1] not in forbidden:
                    extended.add((*walk, target))
        retained = extended

    direct = set()
    endpoint_words = {target: set() for target in vertices}
    for tail in product(vertices, repeat=length):
        walk = (start, *tail)
        increments = tuple(v - u for u, v in zip(walk, walk[1:]))
        if any(sum(selected) == 0 for size in range(1, length + 1)
               for selected in combinations(increments, size)):
            continue
        direct.add(walk)
        reconstructed = [start]
        for increment in increments:
            reconstructed.append(reconstructed[-1] + increment)
        assert tuple(reconstructed) == walk
        assert sum(increments) == walk[-1] - start != 0
        assert increments not in endpoint_words[walk[-1]]
        endpoint_words[walk[-1]].add(increments)
    assert direct == retained
    assert len(retained) >= ((len(vertices) - 1) // 2) ** length
    return len(retained)


if __name__ == "__main__":
    ratios, rotations = check_gaussian_code(4)
    check_rational_covers()
    walks = check_walks()
    print(f"Verified {ratios} Gaussian ratios, {rotations} rotations, two rational covers, and {walks} walks.")

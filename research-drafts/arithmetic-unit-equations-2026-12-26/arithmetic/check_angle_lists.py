"""Integer and Gaussian rational checks for angle-lists.tex."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def sub(z, w):
    return z[0] - w[0], z[1] - w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def rotate(z):
    return -z[1], z[0]


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def head_phase(t):
    return F(1 - t * t, 1 + t * t), F(2 * t, 1 + t * t)


def integer_class(m, n, d):
    j = 0
    while (n * d << j) < m:
        j += 1
    assert n * d << j >= m
    assert j == 0 or (n * d << (j - 1)) < m
    return j


def run(mode):
    points = [(F(x, 5), F(y, 5)) for x in range(17) for y in range(17)]
    n = len(points)
    labels = []
    slopes = defaultdict(set)
    steps = [(F(a, 5), F(b, 5)) for a in range(-5, 6) for b in range(-5, 6)
             if a * a + b * b == 25]
    lookup = set(points)
    for i, x in enumerate(points):
        for j, u in enumerate(steps):
            y = add(x, u)
            if y not in lookup:
                continue
            t = [0, int(5 * y[0] + y[1]), (i * 13 + j * 23) % 9][mode]
            b = head_phase(t)
            a = mul(u, (b[0], -b[1]))
            assert norm(a) == norm(b) == 1
            c = add(x, a)
            d = rotate(sub(a, x))
            scaled = mul((1, -t), y)
            assert add(c, mul((t, 0), d)) == scaled
            assert sub(c, rotate(d)) == add(a, a)
            assert add(c, rotate(d)) == add(x, x)
            assert norm(sub(scaled, mul((t, 1), d))) == 4
            labels.append(((x, a), (y, b)))
            slopes[t, scaled].add(d)
    triples = 0
    for directions in slopes.values():
        for d, e, f in combinations(directions, 3):
            a, b = sub(d, e)
            c, k = sub(d, f)
            assert a * k - b * c != 0
            triples += 1
    left = Counter(a for a, _ in labels)
    right = Counter(b for _, b in labels)
    m = len(labels)
    first = {x: integer_class(m, n, d) for x, d in left.items()}
    second = {x: integer_class(m, n, d) for x, d in right.items()}
    classes = Counter((first[x], second[y]) for x, y in labels)
    for index, assignment in enumerate((first, second)):
        for j, size in Counter(assignment.values()).items():
            mass = sum(count for pair, count in classes.items() if pair[index] == j)
            assert m * size <= n * (1 << j) * mass
    for p, q in [(3, 2), (2, 3)]:
        last = max(p * i + q * j for i, j in classes)
        for s in range(last + 1):
            count = sum(c for (i, j), c in classes.items() if p * i + q * j <= s)
            assert count ** 4 <= 16 ** 4 * n ** 5 * (1 << s)
    return m, triples, len(classes)


if __name__ == "__main__":
    for mode in range(3):
        print("Incidences, triples and class pairs", *run(mode))

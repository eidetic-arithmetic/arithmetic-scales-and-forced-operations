"""Exact finite checks for radial-growth.tex."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def disk():
    vals = [(F(a, 2), F(b, 2)) for a, b in product(range(-4, 5), repeat=2)
            if a or b]
    pairs = opposite = regularized = 0
    for z, w in combinations(vals, 2):
        zz, ww = norm(z), norm(w)
        scale = max(1, zz) * max(1, ww)
        a = (z[0] * w[0] + z[1] * w[1]) / scale
        b = (z[1] * w[0] - z[0] * w[1]) / scale
        left = norm((z[0] - w[0], z[1] - w[1]))
        right = scale * norm((1 - a, b))
        assert left <= right
        if (zz - 1) * (ww - 1) <= 0:
            assert left == right
            opposite += 1
        for m in (2, 3, 7, 25):
            r = 1 - F(1, m)
            assert norm((1 - r * a, r * b)) >= r * norm((1 - a, b))
            regularized += 1
        pairs += 1
    return pairs, opposite, regularized


def val(x, p):
    if not x:
        raise ValueError("must be nonzero")
    a, b = x.numerator, x.denominator
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    while b % p == 0:
        v -= 1
        b //= p
    return v


def truncations():
    vals = sorted({F(a, b) for a in range(-12, 13)
                   for b in range(1, 13) if a})
    checked = deep = differing = 0
    for p in (2, 3, 5, 7):
        orders = {x: val(x, p) for x in vals}
        for u, v in combinations(vals, 2):
            x, y = orders[u], orders[v]
            dx = val(u - v, p)
            dy = val(1 / u - 1 / v, p)
            f = x + y - 2 * dx
            assert f == -x - y - 2 * dy
            for t in range(4):
                ex, ey = max(0, abs(x) - t), max(0, abs(y) - t)
                assert f <= ex + ey + min(t, abs(x)) + min(t, abs(y))
                if (ex or ey) and min(dx, dy) >= -t:
                    assert ex == ey and x == y
                    assert f <= -2 * ex
                    deep += 1
                if bool(ex) != bool(ey):
                    assert min(dx, dy) < -t
                    differing += 1
                checked += 1
    return checked, deep, differing


def good(dq, dw):
    # All radii and lambda times weights in eighths.
    return abs(dq - 8) <= 4 + dw


def stars():
    rng = Random(33251)
    accepted = rejected = admissible = 0
    for _ in range(5000):
        m = rng.randrange(2, 6)
        steps = [(rng.randrange(-8, 25), rng.randrange(-3, 15))
                 for _ in range(2 * m + rng.randrange(3))]
        if not all(abs(sum(dq - 8 for dq, _ in group)) <=
                   3 * m + sum(dw for _, dw in group)
                   for group in combinations(steps, m)):
            rejected += 1
            continue
        accepted += 1
        assert sum(not good(*step) for step in steps) < 2 * m
        for dq, dw in steps:
            if good(dq, dw):
                assert not good(-dq, -dw)
                admissible += 1
    assert accepted and rejected
    return accepted, rejected, admissible


def walks():
    tested = varying = 0
    qmax, wmax = 128, 6
    frontier = {(0, wmax): 1}
    for t in range(1, 9):
        new = {}
        for (q, w), count in frontier.items():
            for v in range(wmax + 1):
                for r in range(qmax + 1):
                    if good(r - q, v - w):
                        assert r <= 12 * t + v - wmax <= 16 * t
                        assert r + v >= 4 * t + wmax
                        assert r + v >= q + w + 4
                        assert not good(q - r, w - v)
                        new[r, v] = new.get((r, v), 0) + count
                        tested += count
                        if w != v:
                            varying += count
        frontier = new
    return tested, varying


def exceptional():
    rng = Random(8179)
    visible = last = 0
    for _ in range(4000):
        size = rng.randrange(5, 50)
        r = rng.randrange(1, size)
        logs = sorted(rng.randrange(10000) for _ in range(size))
        budget = sum(logs[:-r])
        assert sum(v * r > budget for v in logs) <= 2 * r
        assert sum(min(v * r, budget) for v in logs) <= 2 * r * budget

        k = rng.randrange(1, 20)
        # Measure one selected coordinate in tenths of exp(t).
        # Labels are indices, with one active at each step.
        labels = [rng.randrange(8) for _ in range(k)]
        for colour in range(8):
            steps = []
            for label in labels:
                if label == colour:
                    shift = rng.choice([-1, 1]) * (320 * k + 1)
                    steps.append((shift, rng.randrange(-100, 100)))
                else:
                    steps.append((rng.randrange(-6, 7), rng.randrange(-6, 7)))
            for direction in (1, -1):
                word = labels[::direction]
                coords = steps[::direction]
                delta = tuple(map(sum, zip(*coords)))
                if word.count(colour) == 1:
                    assert norm(delta) > (10 * k) ** 2
                    visible += 1
                if not word.count(colour):
                    assert norm(delta) <= (10 * k) ** 2
                    continue
                pos = k - word[::-1].index(colour)
                initial = tuple(map(sum, zip(*coords[:pos])))
                assert norm(tuple(a - b for a, b in zip(delta, initial))) <= (10 * k) ** 2
                assert all(abs((a // (10 * k)) - (b // (10 * k))) <= 1
                           for a, b in zip(delta, initial))
                last += 1
    return visible, last


if __name__ == "__main__":
    print("Disk, opposite and regularized", *disk())
    print("Local bounds, deep agreements and different labels", *truncations())
    print("Stars accepted, rejected, directed edges", *stars())
    print("Path prefixes and changes of weight", *walks())
    print("Visible labels and cells at last marks", *exceptional())

"""Exact finite checks for cycle-rank.tex."""

from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random


def euler(m):
    return sum(gcd(v, m) == 1 for v in range(m))


def cycle_experiment():
    # Abstract gains in additive angle coordinates mod 2*M on a cube.
    # Reversing an edge adds M.
    rng = Random(85454)
    vertices = list(product(range(2), repeat=3))
    adjacent = {p: [q for q in vertices
                    if sum(x != y for x, y in zip(p, q)) == 1] for p in vertices}
    total = monochrome = 0
    for k in range(1, 5):
        for a in range(k + 1, k + 4):
            for odd in (1, 3, 5, 15):
                m = (2**a) * odd
                assert euler(m) == 2**k * euler(m // 2**k)
                one = rng.randrange(2*m)
                b = {p: rng.randrange(2*m) for p in vertices}
                x = {p: one + b[p] + 2*rng.randrange(m) for p in vertices}
                d = {p: F(one, 2) + b[p] for p in vertices}
                step = {}
                for p in vertices:
                    for q in adjacent[p]:
                        if p < q:
                            step[p, q] = (x[p] + b[q] + 2*rng.randrange(m)) % (2*m)
                            step[q, p] = (step[p, q] + m) % (2*m)
                colours = {}
                for (p, q), g in step.items():
                    assert (g - x[p] - b[q]) % 2 == 0
                    c = (g - d[p] - d[q]) / 2
                    assert c.denominator == 1
                    colours[p, q] = c.numerator % 2**k
                assert all(colours[p, q] == colours[q, p] for p, q in step)

                def visit(start, current, length, acc, used):
                    nonlocal total, monochrome
                    if not length:
                        if current == start:
                            assert acc % 2 == 0
                            total += 1
                            if len(used) == 1:
                                assert acc % (2**(k+1)) == 0
                                monochrome += 1
                        return
                    for z in adjacent[current]:
                        visit(start, z, length-1, acc + (-1)**length * step[current, z],
                              used | {colours[current, z]})
                visit(vertices[0], vertices[0], 8, 0, set())
                for i in range(7):
                    assert len({j * 2**i % odd for j in range(odd)}) == odd
    return total, monochrome


def lattice_experiment():
    # Nearest-lattice rounding with inputs scaled by two.
    tests = 0
    for vx, vy in [(1, 2), (-2, 3), (2, 1)]:
        def distance(x, y):
            return sum((a-b)**2 for a, b in zip(x, y))

        # Basis (2,0),(vx,vy) before scaling. Every input has a lattice
        # point within sqrt(4+9), by rounding the second entry first.
        # Thus for the inputs below, |j|<=4, |i|<=6 at a nearest point.
        grid = [(4*i + 2*j*vx, 2*j*vy)
                for i, j in product(range(-6, 7), range(-4, 5))]
        points = list(product(range(-4, 5), repeat=2))
        nearest = {x: min(grid, key=lambda z: distance(x, z)) for x in points}
        errors = set()
        for x, y in product(points, repeat=2):
            target = tuple(x[i] + y[i] for i in range(2))
            for u in grid:
                if abs(u[0]-target[0]) > 1 or abs(u[1]-target[1]) > 1:
                    continue
                z = tuple(u[i] - nearest[x][i] - nearest[y][i] for i in range(2))
                errors.add(z)
                tests += 1
        # Min separation >=2. Rounding errors are in (2+sqrt(2))*V,
        # hence 4*V, where V is the centred Voronoi cell.
        for z in errors:
            assert all(sum(2*a*b for a, b in zip(z, g)) <= 4*sum(a*a for a in g)
                       for g in grid)
        assert len(errors) <= 5**2
    return tests


if __name__ == "__main__":
    print("closed walks and monochrome walks", cycle_experiment())
    print("rounding tests", lattice_experiment())

"""Finite checks for phase-walks.tex, exact rational arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random

ONE = (F(1), F(0))
ZERO = (F(0), F(0))


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c)


def conj(x):
    return (x[0], -x[1])


def minus(x, y):
    return (x[0]-y[0], x[1]-y[1])


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def scale(x, c):
    return (x[0]*c, x[1]*c)


def density_checks():
    # A nonregular graph of rhombi, with two rational directions.
    p = [(i, j) for i, j in product(range(3), repeat=2) if (i+j) % 2 == 0]
    q = [(i, j) for i, j in product(range(3), repeat=2) if (i+j) % 2]
    z = {(i, j): (i+F(3*j, 5), F(4*j, 5)) for i, j in p+q}
    edges = [(x, y) for x, y in product(p, q)
             if mul(minus(z[x], z[y]), conj(minus(z[x], z[y]))) == ONE]
    neigh = {x: [a if x == b else b for a, b in edges if x in (a, b)]
             for x in p+q}
    mass = {x: F(len(neigh[x]), len(edges)) for x in p+q}

    def paths(v, steps):
        if not steps:
            yield ((v,), F(1))
        else:
            for y in neigh[v]:
                for path, weight in paths(y, steps-1):
                    yield ((v,) + path, weight/len(neigh[v]))

    count = nontrivial = 0
    trace = ZERO
    trace_weight = F(0)
    split_weight = F(0)
    k = 3
    for v in p:
        density = defaultdict(F)
        for length in (k-1, k):
            for path, prob in paths(v, length):
                density[path[-1]] += prob / mass[path[-1]]
        for walk, prob in paths(v, 2*k):
            if walk[-1] != v:
                continue
            count += 1
            x, y = walk[k-1:k+1]
            assert (x, y) in edges
            left = prod(F(1, len(neigh[u])) for u in walk[:k-1])
            right = prod(F(1, len(neigh[u])) for u in walk[k+1:])
            left /= density[x]*mass[x]
            right /= density[y]*mass[y]
            value = mass[v]*left*right*density[x]*density[y]/len(edges)
            assert value == prob
            split_weight += value
            trace_weight += prob
            angle = ONE
            directed = ONE
            for j, (a, b) in enumerate(zip(walk, walk[1:])):
                step = minus(z[a], z[b])
                angle = mul(angle, step if j % 2 else conj(step))
                unit = minus(z[b], z[a]) if j % 2 else step
                directed = mul(directed, conj(unit) if j % 2 else unit)
            assert directed == scale(conj(angle), (-1)**k)
            trace = add(trace, scale(directed, prob))
            nontrivial += directed != ONE
    assert trace_weight == split_weight
    assert trace[1] == 0 and 0 < trace[0] <= trace_weight
    assert nontrivial > 0
    return count, nontrivial, trace[0]



def det(rows):
    n = len(rows)
    ans = 0
    for order in permutations(range(n)):
        inv = sum(order[i] > order[j] for i, j in combinations(range(n), 2))
        ans += (-1)**inv*prod(row[t] for row, t in zip(rows, order))
    return ans


def projection_checks():
    rng = Random(1294)
    checked = 0
    for dim in range(1, 5):
        for trial in range(20):
            m = dim+3
            rows = [[rng.randrange(-3, 4) for _ in range(dim)] for _ in range(m)]
            if trial % 3 == 0:
                rows[-1] = rows[0]
            if trial % 5 == 0:
                rows[-2] = [0]*dim
            total = 0
            coeffs = [0]*m
            for ind in combinations(range(m), dim):
                basis = [rows[i] for i in ind]
                weight = abs(det(basis))
                if not weight:
                    continue
                total += weight
                for j, i in enumerate(ind):
                    for row in rows:
                        repl = basis[:j] + [row] + basis[j+1:]
                        coeffs[i] += abs(det(repl))
                        checked += 1
            assert max(coeffs) <= dim*total
    return checked


if __name__ == "__main__":
    print("closed walks, nontrivial phases, trace", density_checks())
    print("determinant exchanges", projection_checks())

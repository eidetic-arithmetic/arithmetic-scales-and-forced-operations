"""Exact checks for exterior-rigidity.tex.

Run with leancap-run python3 -B exterior_rigidity_check.py.
"""

from itertools import combinations, combinations_with_replacement, product
from math import comb

import sympy as sp


def finite(p, n, m):
    """Test every multiset of m projections on F_p^n, all linear pieces."""
    points = list(product(range(p), repeat=n))
    index = {v: i for i, v in enumerate(points)}
    dots = [tuple(sum(x*y for x, y in zip(v, w)) % p for w in points) for v in points]
    # Encode an operator by its values on the entire space.
    ops = []
    for rows in product(dots, repeat=n):
        values = tuple(index[v] for v in zip(*rows))
        if all(values[a] == a for a in values):
            ops.append(values)
    logs = {p**j: j for j in range(n+1)}
    ranks = [logs[len(set(op))] for op in ops]
    costs = [[logs[len({A[x] for x in B})] for A in ops] for B in ops]
    # A set of candidate vectors spans iff no hyperplane contains it.
    masks = [sum(1 << j for j, a in enumerate(row) if a) for row in dots[1:]]
    full = (1 << len(points)) - 1
    eig = [sum(1 << j for j, x in enumerate(A) if x in (0, j)) for A in ops]
    count, equality = 0, 0
    for ids in combinations_with_replacement(range(len(ops)), m):
        count += 1
        h = sum(ranks[i] for i in ids)
        cost = h + sum(costs[i][j] + costs[j][i] for i, j in combinations(ids, 2))
        common = full
        for i in ids:
            common &= eig[i]
        spans = all(common & a for a in masks)
        if spans:
            patterns = [0]*(m+1)
            for j in range(1, len(points)):
                if (common >> j) & 1:
                    patterns[sum(ops[i][j] == j for i in ids)] |= 1 << j
        for r in range(m):
            lower = (2*r+1)*h - r*(r+1)*n
            assert cost >= lower
            joint = spans and all((patterns[r] | patterns[r+1]) & a for a in masks)
            assert (cost == lower) == joint
            equality += int(joint)
    print(f"F_{p}^{n}, {len(ops)} projections, {count} multisets of {m}, "
          f"{equality} equalities across all pieces")


def wedge(x, k):
    """Exterior multiplication from degree k-1 to k, ordered monomials."""
    idx = range(len(x))
    low = {s: j for j, s in enumerate(combinations(idx, k-1))}
    high = list(combinations(idx, k))
    M = sp.zeros(len(high), len(low))
    for i, s in enumerate(high):
        for a, j in enumerate(s):
            M[i, low[s[:a] + s[a+1:]]] = (-1)**a*x[j]
    return M


def exterior():
    triangles = 0
    for m in range(3, 8):
        x = list(range(1, m+1))
        a = [-sum(x[1:])] + [1]*(m-1)
        b = [a[0]+1] + a[1:]
        for k in range(1, m):
            X = wedge(x, k)
            N, H, g = comb(m, k), comb(m-1, k-1), comb(m-2, k-1)
            assert X.rows == N
            assert (wedge(a, k).T * X).rank() == H-g
            P = wedge(b, k).T
            assert (P*X).rank() == H
            J = X*P
            assert J*J == J and J.rank() == H
            vertices = [frozenset(s) for s in combinations(range(m), k)]
            basis = [wedge(e, k) for e in sp.eye(m).tolist()]
            edges = {}
            for i, j in product(range(m), repeat=2):
                A = basis[i]*basis[j].T
                for t, s in A.todok():
                    T, S = vertices[t], vertices[s]
                    if i == j:
                        assert T == S and i in S and A[t, s] == 1
                        continue
                    assert S-T == {j} and T-S == {i}
                    edges[T, S] = A[t, s]
            assert len(edges) == N*k*(m-k)
            for (T, S), value in edges.items():
                assert edges[S, T] * value == 1
                for R in vertices:
                    if (R, T) in edges and (R, S) in edges:
                        sign = 1 if len(S & T & R) == k-1 else -1
                        assert edges[R, T]*value == sign*edges[R, S]
                        triangles += 1
    print(f"checked all exterior ranks from m=3 to 7, {triangles} directed triangles")


def twisted():
    # Work modulo 3 on polynomial coefficients, never just F_3 inputs.
    t, u = sp.symbols("t u")
    powers = [1, 3, 9]
    gauges = [sp.Matrix([[1, i, 1], [1, i+1, j], [0, 0, 1]])
              for i, j in [(2, 1), (1, -1), (0, 2)]]

    def modzero(M):
        return all(sp.expand(entry) == 0 or
                   sp.Poly(entry, t, u, modulus=3).is_zero for entry in M)

    def edge(i, j, v):
        return gauges[i] * sp.diag(*(v**q for q in powers))*gauges[j].inv()

    assert modzero(edge(1, 0, t+u) - edge(1, 0, t) - edge(1, 0, u))
    assert modzero(edge(2, 1, t)*edge(1, 0, u) - edge(2, 0, t*u))
    assert not modzero(edge(2, 1, t)*edge(1, 0, u) + edge(2, 0, t*u))

    def coeff(i, j, q):
        return edge(i, j, t).applyfunc(lambda z: sp.expand(z).coeff(t, q))

    D = [coeff(0, 1, q)*coeff(1, 0, q) for q in powers]
    assert sum(D, sp.zeros(3)) == sp.eye(3)
    for q, A in zip(powers, D):
        assert A.rank() == 1 and A*A == A
        assert A == coeff(0, 2, q)*coeff(2, 0, q)
        for r in powers:
            if r != q:
                assert coeff(0, 1, r)*coeff(1, 0, q) == sp.zeros(3)
    print("recovered all three Frobenius degrees after separate changes of basis")


if __name__ == "__main__":
    finite(2, 3, 4)
    finite(3, 2, 5)
    exterior()
    twisted()

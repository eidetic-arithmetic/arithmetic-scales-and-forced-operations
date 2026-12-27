"""Integral tree tests and sharp small realizations from Integral-Trees.tex.

The finite prime list assumes the strict width test in Theorem 1.1.
This module computes that list and checks supplied frames. It also gives
explicit unimodular matrices for the small scalar cases of section 6.
"""
from collections import Counter
from fractions import Fraction
from math import comb

import sympy as sp


def prefix_data(dims, sides, root, branches):
    """Return (node count, weight, correction) in the given addition order.

    sides maps each signed edge to (source label, target label, table rank).
    branches lists (parent index, signed edge), with node 0 the root.
    """
    if root not in range(len(dims)) or min(dims) < 0:
        raise ValueError("bad vertex dimensions or root")
    vertices, used = [root], [set()]
    counts = Counter(vertices)
    weight, correction = dims[root], 0
    for parent, edge in branches:
        if parent not in range(len(vertices)) or edge == 0 or edge not in sides:
            raise ValueError("unknown node or edge")
        i, j, p = sides[edge]
        if not (i in range(len(dims)) and j in range(len(dims)) and
                max(dims[i], dims[j]) <= p <= dims[i]+dims[j]):
            raise ValueError("inconsistent table dimension")
        if (vertices[parent] != i or sides.get(-edge) != (j, i, p) or
                edge in used[parent]):
            raise ValueError("not locally injective or inconsistent edge")
        used[parent].add(edge)
        vertices.append(j)
        used.append({-edge})
        weight += p-dims[i]
        correction = max(correction, counts[j] - (weight-dims[j]))
        counts[j] += 1
    return len(vertices), weight, correction


def test_primes(width, data):
    """Exact prime cutoff. Each tuple (size,weight,correction) counts one tree.

    The optional fourth entry is a positive integer multiplicity.
    Pair and vertex minimum width requirements are separate.
    """
    terms = Counter()
    for row in data:
        n, w, c = row[:3]
        multiplicity = row[3] if len(row) == 4 else 1
        if (len(row) not in (3, 4) or min(n, multiplicity) <= 0 or
                min(w, c) < 0 or width <= w+c):
            raise ValueError("invalid tree data or width without strict surplus")
        terms[width-w-c] += n*multiplicity
    p = 2
    while sum(Fraction(value, p**power) for power, value in terms.items()) >= p-1:
        yield int(p)
        p = sp.nextprime(p)


def frame_nullity(dims, sides, width, root, branches, frames, modulus):
    """Dimension of (2.1) for supplied full unimodular frames mod a prime.

    The determinant signs can separately be read from the frame matrices.
    """
    if not sp.isprime(modulus):
        raise ValueError("use a prime modulus")
    p = int(modulus)
    branches = tuple(branches)
    prefix_data(dims, sides, root, branches)
    if width < max(tuple(dims)+tuple(e[2] for e in sides.values())):
        raise ValueError("insufficient width")
    for e, (i, _, _) in sides.items():
        mat = sp.Matrix(frames[e])
        if (mat.shape != (width-dims[i],)*2 or not all(v.is_Integer for v in mat)
                or mat.det() % p not in {1, p-1}):
            raise ValueError("invalid determinant or frame")
    # At each step write the old vector in the oriented frame, impose
    # zeros on the final entries and transport the rest to the other side.
    h = width-dims[root]
    maps = [sp.eye(h)]
    constraints = sp.zeros(0, h)
    for parent, e in branches:
        ell = width-sides[e][2]
        basis = sp.Matrix(frames[e])
        v = basis.inv_mod(p)*maps[parent] if basis.rows else maps[parent]
        constraints = constraints.col_join(v[ell:, :])
        maps.append((sp.Matrix(frames[-e])[:, :ell]*v[:ell, :]) % p)
    field = sp.GF(p)
    return h-constraints.to_DM().convert_to(field).rank()


def tree_counts(m, n):
    """Numbers of rooted admissible trees up to size n in the free case."""
    if min(m, n) < 1:
        raise ValueError("positive letter count and node bound required")
    return tuple(2*m*comb((2*m-1)*j+1, j-1)//((2*m-1)*j+1)
                 for j in range(1, n+1))


def scalar_bounds(m, n):
    """Lower and upper bounds, using the actual rooted counts in the upper."""
    counts = tree_counts(m, n)
    if m == 1 or n <= 2:
        w = max(2, n)
        return w, w
    t = (n-1)//2
    row_count = 1+2*m*sum((2*m-1)**j for j in range(t))
    neighbors = (2*m-2)*(n-2)+2
    low = max(n-2+neighbors.bit_length(), row_count.bit_length())
    if n == 3 or m == 2 and n in (4, 5):
        return low, low
    total = sum(j*c for j, c in enumerate(counts, 1))
    return low, n+total.bit_length()


def _triple(i):
    """Two triples in a common rank-five dual lattice, zero-based orientation i."""
    c = ((0, 1, 0, 1), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 0))
    e = ((0, 1, 1, 1), (1, 0, 0, 1), (0, 1, 0, 0), (0, 0, 0, 0))
    top = sp.eye(5)[:3, :]
    b = sp.Matrix([[row[j] for j in range(4) if j != i]
                   for row in (c[i], e[i])]).row_join(sp.eye(2))
    b = b.col_join(sp.ones(1, 3)*top-sp.ones(1, 2)*b)
    return top.col_join(b)


def sharp_two_letters(nodes):
    """Return signed-edge matrices, first coordinate observed, through 4 or 5 nodes."""
    if nodes not in (4, 5):
        raise ValueError("choose 4 or 5 nodes")
    d = 5 if nodes == 4 else 7
    result = {}
    for edge in (1, 2):
        i, j = 2*edge-2, 2*edge-1
        matrix = sp.zeros(d)
        matrix[0, i+1] = matrix[j+1, 0] = 1
        if nodes == 4:
            partial = sp.Matrix([[1, 1, 0], [1, 0, 1], [1, 1, 1]])
        else:
            a, b = _triple(i), _triple(j)
            swap = a[3:, :].col_join(a[:3, :])
            partial = b[:5, :].inv()*swap[:5, :]
            assert b*partial == swap
        cols = [r for r in range(1, d) if r != i+1]
        rows = [r for r in range(1, d) if r != j+1]
        for r, row in enumerate(rows):
            for t, col in enumerate(cols):
                matrix[row, col] = partial[r, t]
        assert abs(matrix.det()) == 1 and all(v.is_Integer for v in matrix)
        result[edge], result[-edge] = matrix, matrix.inv()
    return result

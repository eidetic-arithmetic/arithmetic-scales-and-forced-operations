"""Replay exact scalar constructions, local tests and finite counts."""
from itertools import combinations, product

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from integral_trees import (
    frame_nullity, prefix_data, scalar_bounds, sharp_two_letters,
    test_primes, tree_counts,
)


def full_smith(rows):
    normal = smith_normal_form(rows, domain=sp.ZZ)
    return all(abs(normal[i, i]) == 1 for i in range(rows.rows))


for size in (4, 5):
    moves = sharp_two_letters(size)
    width = moves[1].rows
    assert scalar_bounds(2, size) == (width, width)
    for e, a in moves.items():
        assert a*moves[-e] == sp.eye(width)
    count = [0]*size

    def verify(nodes, first, previous):
        count[len(nodes)-1] += 1
        assert full_smith(sp.Matrix.vstack(*(matrix[:1, :] for matrix, _ in nodes)))
        if len(nodes) == size:
            return
        for i in range(first, len(nodes)):
            matrix, forbidden = nodes[i]
            for e, a in moves.items():
                if e == forbidden or (i == first and e <= previous):
                    continue
                verify(nodes+[(a*matrix, -e)], i, e)

    verify([(sp.eye(width), 0)], 0, -3)
    assert tuple(count) == tree_counts(2, size)
    print("Exact integer assignments, two letters, width", width, "rooted trees", count)

# Every pair of distinct nonzero binary rows has a unit minor over Z.
for h in range(2, 8):
    values = list(product(range(2), repeat=h))[1:]
    for u, v in combinations(values, 2):
        assert any(abs(u[i]*v[j]-u[j]*v[i]) == 1 for i, j in combinations(range(h), 2))
    m = len(values)//2
    assert scalar_bounds(m, 3) == (h+1, h+1)
print("Binary stars through hidden rank", h)

# A table of rank two on two scalar coordinates can be given by
# x=z, y=z+3t. Modulo three reducing x,y alone would lose t.
sides = {1: (0, 0, 2), -1: (0, 0, 2)}
for p in (2, 3, 5):
    frames = {1: sp.eye(2), -1: sp.Matrix([[0, -1], [1, 0]])}
    assert frame_nullity([1], sides, 3, 0, [(0, 1)], frames, p) == 1
    assert frame_nullity([1], sides, 3, 0, [(0, 1), (1, 1)], frames, p) == 0
    frames[-1] = sp.eye(2)
    assert frame_nullity([1], sides, 3, 0, [(0, 1), (1, 1)], frames, p) == 1
print("Frame dimensions in the congruence example at primes 2, 3, 5")

# One deterministic letter, followed by two opposite free branches with
# the same orientation at different nodes. c(B) detects the repeated label.
sides.update({2: (0, 0, 1), -2: (0, 0, 1)})
tree = [(0, 2), (0, 1), (1, 1)]
assert prefix_data([1], sides, 0, tree) == (4, 3, 1)
frames = {i: sp.eye(4) for i in sides}
assert frame_nullity([1], sides, 5, 0, tree, frames, 3) == 3
frames[2] = sp.eye(4).elementary_row_op(op="n<->m", row1=2, row2=3)
assert frame_nullity([1], sides, 5, 0, tree, frames, 3) == 2
assert list(test_primes(5, [(4, 3, 1)])) == [2]
for dims, sides0 in [([1], {e: (0, 0, 2) for e in (-1, 1)}),
                     ([0, 1], {1: (0, 1, 1), -1: (1, 0, 1)})]:
    w = max(max(dims), sides0[1][2])
    data = {e: sp.eye(w-dims[i]) for e, (i, _, _) in sides0.items()}
    assert frame_nullity(dims, sides0, w, 0, [(0, 1)], data, 2) == 0
print("Deterministic step, zero invisible rank and first repeated label verified")

# For a path with two traversals of one free letter, rank failure
# means the two (h-1)-dimensional domains coincide. Count the choices
# of projective normal over several prime fields.
for p in (2, 3, 5, 7):
    for h in (3, 4):
        normals = [x for x in product(range(p), repeat=h) if next((v for v in x if v), 0) == 1]
        assert len(normals) == (p**h-1)//(p-1)
        assert sp.Rational(1, len(normals)) <= sp.Rational(3, (p-1)*p**(h-2))
print("Two-step repeated-edge probability bound at 8 dimension and prime choices")

for size in range(3, 9):
    lower, upper = scalar_bounds(2, size)
    assert lower > size and upper >= lower
    data = [(j, j, 0, c) for j, c in enumerate(tree_counts(2, size), 1)]
    limits = list(test_primes(lower, data))
    if size >= 6:
        assert not list(test_primes(upper, data))
    print("Two letters, nodes", size, "proved interval", (lower, upper),
          "sufficient primes at lower width", limits)

for m in range(1, 12):
    for n in range(1, 12):
        a, b = scalar_bounds(m, n)
        assert b >= a >= max(n, 2)
        if m == 1 or n <= 2:
            assert a == b == max(n, 2)
for d in range(1, 30):
    for h in range(2*d, 2*d+30):
        assert 2**h-1 <= (2**d-1)*3**(h-d)
print("Scalar bounds and 870 odd-prime spread estimates passed")

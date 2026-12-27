"""Deterministic checks of affine_trees.py, including simultaneous branching."""
from itertools import combinations
from math import comb

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from affine_trees import Table, TreeLift, bounded_readings


def validate_edges(lift):
    for e, matrix in lift.T.items():
        assert matrix*lift.T[-e] == sp.eye(lift.width+1)
        assert abs(matrix.det()) == 1
        assert matrix[-1, :] == sp.eye(lift.width+1)[-1, :]
        assert all(x.is_Integer for x in matrix)
        rows, w = lift.readings(lift.source[e], [(0, e)])
        assert rows[:, :-1].rank() == w


def index(rows):
    normal = smith_normal_form(rows, domain=sp.ZZ)
    return abs(sp.prod(normal[k, k] for k in range(min(normal.shape))))


def row_product(row, matrix, p):
    return [sum(x*y for x, y in zip(row, column)) % p for column in zip(*matrix)]


def mod_product(a, b, p):
    return [row_product(row, b, p) for row in a]


def pivot(space, row, p):
    """A nonzero residue minor certifies the corresponding lower bound over Q."""
    row = list(row)
    for j, old in space:
        if row[j]:
            row = [(a-row[j]*b) % p for a, b in zip(row, old)]
    for j, x in enumerate(row):
        if x:
            inv = pow(x, -1, p)
            return space+[(j, [(v*inv) % p for v in row])]
    return space


def all_trees(lift, root, max_nodes):
    """Enumerate rooted trees once each by breadth-first parent and edge order."""
    p = 2**61-1  # a prime, only used for exact rank certificates
    d = lift.width
    moves = {e: [[int(a) % p for a in row] for row in matrix[:d, :d].tolist()]
             for e, matrix in lift.T.items()}
    start = [[int(v) for v in row] for row in sp.eye(d).tolist()]
    space = []
    for row in start[:lift.dims[root]]:
        space = pivot(space, list(map(int, row)), p)
    counts = [0]*max_nodes

    def walk(nodes, rows, weight, parent, last):
        counts[len(nodes)-1] += 1
        assert len(rows) == min(d, weight)
        if len(nodes) == max_nodes:
            return
        for v in range(parent, len(nodes)):
            i, forbidden, current = nodes[v]
            for e in lift.outgoing[i]:
                if e == forbidden or (v == parent and e <= last):
                    continue
                j = lift.target[e]
                state = mod_product(moves[e], current, p)
                expanded = rows
                if len(rows) < d:
                    for row in state[:lift.dims[j]]:
                        expanded = pivot(expanded, row, p)
                walk(nodes+[(j, -e, state)], expanded, weight+lift.free[e], v, e)

    walk([(root, 0, start)], space, lift.dims[root], 0, -len(moves)-1)
    return counts


free = Table(0, 0, [[1, 0]], [[0, 1]])
two = TreeLift([1], [free, free], 7)
validate_edges(two)
counts = all_trees(two, 0, 8)
# Each of four child positions carries a possibly empty ternary rooted tree.
assert counts == [4*comb(3*(n-1)+4, n-1)//(3*(n-1)+4) for n in range(1, 9)]
print("Two free letters, width", two.width, "N", two.N)
print("Rooted trees, by number of nodes", counts, "total", sum(counts))

# Tiny obstruction to integral saturation, verified with the constructed lifts.
small = TreeLift([1], [free]*4, 3)
star_indices = []
for a, b in combinations(small.outgoing[0], 2):
    rows, w = small.readings(0, [(0, a), (0, b)])
    assert w == 3
    star_indices.append(index(rows[:, :-1]))
assert min(star_indices) == 1 and max(star_indices) > 1
for e in small.T:
    rows, _ = small.readings(0, [(0, e)])
    assert index(rows[:, :-1]) == 1
print("Two-edge stars, exact indices",
      {v: star_indices.count(v) for v in sorted(set(star_indices))})

# A free choice in one direction, a lattice congruence, an invertible
# plane motion and a pair with nontrivial integer sections on both sides.
tables = [
    Table(0, 1, [[1, 0]], [[1, 3], [0, 1]], (2, 3, 5)),
    Table(0, 0, [[1, 0]], [[1, 3]], (5, 7)),
    Table(1, 1, sp.eye(2), [[1, 1], [0, 1]], (1, -2, 0, 2)),
    Table(0, 0, [[2, 3]], [[5, 7]], (-2, 3)),
]
mixed = TreeLift([1, 2], tables, 6)
validate_edges(mixed)
mixed_counts = [all_trees(mixed, v, 6) for v in range(2)]
assert mixed_counts[0][-1] > 100 and mixed_counts[1][-1] > 100
print("Mixed dimensions with shifted sublattices", mixed_counts)
for e, table in enumerate(tables, 1):
    rows, _ = mixed.readings(table.i, [(0, e)])
    pair = sp.Matrix(table.source).col_join(sp.Matrix(table.target))
    shift = sp.Matrix(table.shift)
    coords, parameters = pair.gauss_jordan_solve(rows[:, :-1].row_join(rows[:, -1:]-shift))
    assert not parameters.rows
    assert all(c.is_Integer for c in coords)
    assert index(coords[:, :-1]) == 1
print("Exact lattice image of all", len(tables), "shifted pairs verified")

# Zero-dimensional fibres and a zero-dimensional vertex.
pt = TreeLift([0, 1], [Table(0, 1, sp.zeros(0, 1), [[1]])], 1)
validate_edges(pt)
zero = TreeLift([0], [Table(0, 0, sp.zeros(0, 0), sp.zeros(0, 0))], 0)
validate_edges(zero)

# Polynomial factors at duplicated labels and propagation around loops.
id2 = sp.eye(2)
x, y = sp.symbols("x0 x1")
for degree in range(6):
    def common(choices):
        return bounded_readings([2], choices, degree)

    spaces, maps = common([Table(0, 0, id2, sp.diag(2, 3), label=1),
                           Table(0, 0, id2, sp.diag(4, 6), label=1)])
    assert len(spaces[0]) == 1
    translation = [Table(0, 0, id2, id2, label="one"),
                   Table(0, 0, id2, id2, (0, 0, 1, 0), "one")]
    spaces, maps = common(translation)
    assert len(spaces[0]) == degree+1 and all(not f.has(x) for f in spaces[0])
    spaces, maps = common(translation+[Table(0, 0, id2, [[0, 1], [1, 0]])])
    assert len(spaces[0]) == 1
    spaces, maps = common([Table(0, 0, id2, id2, label=1),
                           Table(0, 0, id2, -id2, label=1)])
    assert len(spaces[0]) == sum(k+1 for k in range(0, degree+1, 2))
    assert maps[1] == maps[2] == sp.eye(len(spaces[0]))
    spaces, maps = bounded_readings([1, 2], tables[:1], degree)
    assert all(len(basis) == degree+1 for basis in spaces)
    assert maps[1].det() != 0
    z0, z1 = sp.symbols("z0 z1")
    inp = sp.Matrix([[f.subs(x, z0+2) for f in spaces[0]]])
    out = sp.Matrix([[f.subs({x: z0+3*z1+3, y: z1+5}) for f in spaces[1]]])
    assert (inp*maps[1]-out).applyfunc(sp.expand).is_zero_matrix
print("Common polynomial spaces and updates through degree", degree)

for invalid in [lambda: TreeLift([1], [free], 1),
                lambda: TreeLift([1], [Table(0, 0, [[2]], [[1]])]),
                lambda: small.readings(0, [(0, 1), (0, 1)]),
                lambda: small.readings(0, [(0, 1), (1, -1)]),
                lambda: TreeLift([1], [Table(0, 0, [[0]], [[1]])])]:
    try:
        invalid()
    except ValueError:
        pass
    else:
        raise AssertionError("invalid tree or table accepted")
print("All affine tree checks passed")

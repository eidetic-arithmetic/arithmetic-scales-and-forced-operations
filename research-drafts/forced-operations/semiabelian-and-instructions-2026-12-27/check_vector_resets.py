"""Exact checks for the quadratic vector reset construction."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement

from sympy import Matrix, Poly, nextprime, resultant, symbols


def quadratic(values):
    return sum(x*x for x in values)+sum(values)**2


def check_reset(outputs):
    size = 10*outputs
    rows = []
    prime = 1
    for _ in range(outputs):
        block = []
        for _ in range(size):
            prime = int(nextprime(prime))
            block.append(prime)
        p, *q = block
        rows.append((p, (1, *q)))

    def reading(j):
        return tuple((-p)**j*quadratic(tuple(q**j for q in qs)) for p, qs in rows)

    def record(j):
        even = 2*((j+1)//2)
        core = tuple(tuple(p**(even//2)*q**even for q in qs) for p, qs in rows)
        differences = tuple(x-quadratic(block) for x, block in zip(reading(j), core))
        return core, differences

    def read(state):
        core, differences = state
        return tuple(quadratic(block)+correction for block, correction in zip(core, differences))

    def step(state):
        core, _ = state
        update = tuple(tuple(Fraction(y, p*q*q) for y, q in zip(block, qs))
                       for (p, qs), block in zip(rows, core))
        return update, (0,)*outputs

    for j in range(2, 18):
        state = record(j)
        assert read(state) == reading(j)
        parent = 2*((j+1)//2)-2
        assert parent < j and step(state) == record(parent)
        t = j % 2
        standard = tuple(tuple(p**(j//2)*q**j for q in qs) for p, qs in rows)
        assert reading(j) == tuple((-p)**t*quadratic(block) for (p, _), block in zip(rows, standard))
    print(f"With {outputs} outputs, one reset step passes all 16 positions on "
          f"{outputs*size+outputs} registers.")


def check_residues_and_face():
    # Three independent ordinary incidence rows have binary rank two.
    rows = Matrix(((1, 1, 0), (1, 0, 1), (0, 1, 1)))
    assert rows.det() == -2
    assert all(a == (b+c) % 2 for a, b, c in zip(rows.row(0), rows.row(1), rows.row(2)))
    assert len({j for i in range(3) for j in range(3) if rows[i, j]}) <= 2*2

    axes = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
    extra = ((1, 1, 0, 0, 0, 0), (0, 0, 0, 1, 1, 0))
    points = ((0,)*6,) + axes + extra
    candidates = set(range(2, 7))  # Exclude the first pure axis in advance.
    affine = Matrix(tuple((1, *point) for point in points))
    relations = Matrix.hstack(*affine.T.nullspace()).T
    rhs = -sum((relations[:, i] for i in range(len(points)) if i not in candidates),
               Matrix.zeros(relations.rows, 1))
    values = None
    for size in range(1, relations.rows+1):
        for support in combinations(sorted(candidates), size):
            cols = relations[:, list(support)]
            if cols.rank() < size:
                continue
            try:
                weights, _ = cols.gauss_jordan_solve(rhs)
            except ValueError:
                continue
            if not all(w > 0 for w in weights):
                continue
            positive = dict(zip(support, weights))
            values = Matrix([positive.get(i, int(i not in candidates)) for i in range(len(points))])
            break
        if values is not None:
            break
    assert values is not None and relations*values == Matrix.zeros(relations.rows, 1)
    function, _ = affine.gauss_jordan_solve(values)
    selected = {i for i, value in enumerate(values) if not value}
    assert affine*function == values
    assert selected <= candidates and len(candidates-selected) <= relations.rows
    assert selected & {1, 2, 3} and selected & {4, 5, 6}
    print("The residue check exercises a rank drop modulo two. The exact face still meets both blocks.")


def check_vandermonde():
    q = (1, 3, 5)
    pairs = tuple(combinations_with_replacement(range(len(q)), 2))
    base = tuple(-2*q[i]*q[j] for i, j in pairs)
    t, a = 1, 2

    def read(j):
        return (-2)**j*quadratic(tuple(p**j for p in q))

    matrix = Matrix([[z**(a*h) for z in base] for h in range(len(base))])
    inverse = matrix.inv()
    for u in (0, 1, 6):
        start = t+a*u
        shifted = Matrix([read(start+a*h) for h in range(len(base))])
        components = inverse*shifted
        assert tuple(components) == tuple(2*z**start for z in base)
    print("Six stable shifts recover every vertex and mixed monomial in the three-variable block.")


def eliminant(child_rate, parent_rate, constants):
    u, z0, z1, t0, t1 = symbols("u z0 z1 t0 t1")
    root_order = 2*parent_rate
    value = u-quadratic((t0, t1))
    for root, coordinate, constant in zip((t0, t1), (z0, z1), constants):
        value = resultant(root**root_order-constant*coordinate**child_rate, value, root)
    poly = Poly(value, u, z0, z1)
    degree = root_order**2
    assert poly.degree(u) == degree and poly.coeff_monomial(u**degree) == 1
    assert all(child_rate*i+parent_rate*(j+k) == child_rate*degree
               for i, j, k in poly.monoms())
    top = sum(coefficient*u**i*z0**j*z1**k for (i, j, k), coefficient in poly.terms()
              if i+j+k == poly.total_degree())
    return poly, top


def check_elimination():
    y0, y1 = symbols("y0 y1")
    s = (-2, -18)
    stable_top = quadratic((2*y0, 3*y1))
    for a, b in ((1, 2), (2, 1), (1, 1)):
        phi, top = eliminant(a, b, tuple(base**b for base in s))
        for parameter in range(3):
            j, parent = 1+a*parameter, b*parameter
            observation = (-2)**j*quadratic((1, 3**j))
            parent_vertices = tuple(base**parent for base in s)
            assert phi.eval(dict(zip(phi.gens, (observation, *parent_vertices)))) == 0
        u, z0, z1 = phi.gens
        assert not Poly(top.subs({u: stable_top, z0: y0**2, z1: 0}), y0, y1).is_zero
        if a < b:
            assert top == u**16
        elif a > b:
            assert not top.has(u)

    matching, top = eliminant(1, 1, (4, 9))
    u, z0, z1 = matching.gens
    assert Poly(top.subs({u: stable_top, z0: y0**2, z1: y1**2}), y0, y1).is_zero
    print("Exact elimination tests both unequal slopes and opposite parity at equal slopes.")
    print("The equal-slope, matching-scale control has a zero leading equation.")


if __name__ == "__main__":
    check_reset(2)
    check_reset(3)
    check_residues_and_face()
    check_vandermonde()
    check_elimination()

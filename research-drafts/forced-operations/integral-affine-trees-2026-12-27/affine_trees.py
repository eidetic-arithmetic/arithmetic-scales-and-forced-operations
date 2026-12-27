"""Integer reversible tree lifts and exact bounded-degree common readings.

Edges are numbered 1,2,... in the supplied order. Use -e for the inverse.
The ith observation starts at coordinate 0 of its own width-D space.
The construction uses SymPy 1.14 or later.
"""

from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb, factorial, prod

import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp


@dataclass(frozen=True)
class Table:
    """Pairs are the rows of the two affine maps evaluated at the same z.

    source and target are matrices on z. The optional shift is one vector,
    input shift followed by output shift. Tables with one common non-None
    label must have the same two vertices.
    """
    i: int
    j: int
    source: object
    target: object
    shift: tuple = ()
    label: object = None


def _tables(dims, tables, integral=True):
    if not dims or any(type(n) is not int or n < 0 for n in dims):
        raise ValueError("use a nonempty list of nonnegative vertex dimensions")
    for table in tables:
        i, j = table.i, table.j
        if not (0 <= i < len(dims) and 0 <= j < len(dims)):
            raise ValueError("unknown vertex")
        left, right = sp.Matrix(table.source), sp.Matrix(table.target)
        if left.cols != right.cols or (left.rows, right.rows) != (dims[i], dims[j]):
            raise ValueError("incompatible projections")
        pair = left.col_join(right)
        shift = sp.zeros(pair.rows, 1) if not table.shift else sp.Matrix(table.shift)
        if shift.shape != (pair.rows, 1):
            raise ValueError("one shift entry per coordinate")
        values = pair.row_join(shift)
        if any(v.is_Rational is not True for v in values):
            raise ValueError("use exact rationals")
        if integral and any(v.is_Integer is not True for v in values):
            raise ValueError("integer input required for lattice construction")
        if pair.rank() != pair.cols:
            raise ValueError("use a basis for the table direction")
        if left.rank() != left.rows or right.rank() != right.rows:
            raise ValueError("both projections must be onto")
        yield i, j, left, right, shift[:left.rows, :], shift[left.rows:, :], table.label


def exponent(h, b):
    """Uniform integer from Affine Tables, Proposition 4.1."""
    h, b = max(1, h), max(1, b)
    c = max(comb(t, j)*b**(t-j) for t in range(h) for j in range(t+1))
    bound = 2*factorial(h)*(2*c)**h
    return 2**(h+1)*factorial(h)*prod(map(factorial, range(h)))*h*h*bound**2


def _flag(h, a):
    # Monomials in descending order. Column j is (z-a)^(h-1-j).
    return sp.Matrix(h, h, lambda i, j: comb(h-1-j, i-j)*(-a)**(i-j) if i >= j else 0)


def _split(projection):
    """Lower coordinates of z in (a section, kernel basis) for an onto map."""
    d, p = projection.shape
    if d == 0:
        return sp.eye(p)
    diag, left, right = smith_normal_decomp(projection, domain=sp.ZZ)
    if any(abs(diag[i, i]) != 1 for i in range(d)):
        raise ValueError("a projection misses integer points")
    section = right[:, :d]*diag[:, :d].inv()*left
    basis = section.row_join(right[:, d:])
    return basis.inv()[d:, :]


def _side(projection, shift, width, number):
    # Convert (table parameter z, invisible coordinates l, 1) to (x, hidden, 1).
    d, p = projection.shape
    ell = width-p
    flag = _flag(width-d, number)
    top = projection.row_join(sp.zeros(d, ell)).row_join(shift)
    bottom = (flag[:, ell:]*_split(projection)).row_join(flag[:, :ell])
    return top.col_join(bottom.row_join(sp.zeros(width-d, 1))).col_join(sp.eye(width+1)[-1:, :])


class TreeLift:
    """One certified choice of unimodular updates in homogeneous coordinates."""

    def __init__(self, dims, tables, width=None):
        dims = self.dims = tuple(dims)
        data = tuple(_tables(dims, tables))
        minimum = max(dims + tuple(row[2].cols for row in data))
        self.width = minimum if width is None else width
        if type(self.width) is not int or self.width < minimum:
            raise ValueError("width below the pair minimum or not an integer")
        D = self.width
        self.outgoing = outgoing = [[] for _ in dims]
        self.source, self.target, self.free = {}, {}, {}
        for e, row in enumerate(data, 1):
            i, j, a = row[:3]
            for step, x, y in ((e, i, j), (-e, j, i)):
                outgoing[x].append(step)
                self.source[step], self.target[step] = x, y
                self.free[step] = a.cols-dims[x]
        self.N = exponent(D-min(dims), max(map(len, outgoing))-1)
        self.T = {}
        for e, (i, j, a, b, s, t, _) in enumerate(data, 1):
            p, ell = a.cols, D-a.cols
            left = _side(a, s, D, outgoing[i].index(e))
            right = _side(b, t, D, outgoing[j].index(-e))
            shear = sp.Matrix(ell, ell, lambda r, c:
                              comb(self.N, c-r) if c >= r else 0)
            forward = right * sp.diag(sp.eye(p), shear, 1) * left.inv()
            self.T[e], self.T[-e] = forward, forward.inv()

    def readings(self, root, branches):
        """Return (homogeneous rows at all nodes in order, assignment dimension).

        branches lists (existing parent index, signed edge) for successive nodes.
        Node zero is the root. Each node must use distinct outgoing orientations,
        counting also the one pointing back toward its parent.
        """
        if not 0 <= root < len(self.dims):
            raise ValueError("unknown root")
        states = [(root, sp.eye(self.width+1), set())]
        weight = self.dims[root]
        for parent, e in branches:
            if not 0 <= parent < len(states) or e not in self.source:
                raise ValueError("unknown parent or edge")
            vertex, transform, used = states[parent]
            if vertex != self.source[e] or e in used:
                raise ValueError("not a locally injective labelled tree")
            used.add(e)
            states.append((self.target[e], self.T[e]*transform, {-e}))
            weight += self.free[e]
        rows = sp.Matrix.vstack(*(m[:self.dims[i], :] for i, m, _ in states))
        return rows, weight


def _monomials(values, degree):
    return tuple(prod(factors, start=sp.S.One) for d in range(degree+1)
                 for factors in combinations_with_replacement(values, d))


def _substitution(a, shift, degree):
    """Coefficient map for pullback by z -> a z + shift."""
    p = a.cols
    if p == 0:
        return sp.Matrix([[1]])  # every onto projection from dimension zero is zero
    z = sp.symbols(f"z:{p}")
    powers = {monomial: k for k, monomial in enumerate(_monomials(z, degree))}
    values = _monomials(tuple(a*sp.Matrix(z)+shift), degree)
    out = sp.zeros(len(powers), len(values))
    for column, function in enumerate(values):
        for indices, coeff in sp.Poly(function, *z).terms():
            monomial = prod(v**n for v, n in zip(z, indices))
            out[powers[monomial], column] = coeff
    return out


def bounded_readings(dims, tables, degree):
    """Largest jointly updatable degree-b spaces by simultaneous polynomial identities.

    Return the tuple of polynomial bases and a dict matching each 1-based table
    index to its pullback matrix. Columns give output basis functions on inputs.
    This computes a degree truncation of the polynomial algebra, not field generators.
    """
    if type(degree) is not int or degree < 0:
        raise ValueError("use a nonnegative integral degree")
    dims = tuple(dims)
    blocks = {}
    for e, (i, j, a, b, s, t, label) in enumerate(_tables(dims, tables, False), 1):
        key = (False, e) if label is None else (True, label)
        item = blocks.setdefault(key, (i, j, [], [], []))
        if (i, j) != item[:2]:
            raise ValueError("same label on different endpoints")
        item[2].append(_substitution(a, s, degree))
        item[3].append(_substitution(b, t, degree))
        item[4].append(e)
    constraints = [(i, j, sp.Matrix.vstack(*a), sp.Matrix.vstack(*b), indices)
                   for i, j, a, b, indices in blocks.values()]
    bases = [sp.eye(comb(n+degree, degree)) for n in dims]
    while True:
        for i, j, a, b, _ in constraints:
            x, y = bases[i], bases[j]
            kernel = sp.Matrix.hstack(*((a*x).row_join(-b*y)).nullspace())
            # Both projections on this kernel are injective by dominance.
            # Use one strict decrease per pass, also when i == j.
            if kernel.cols < x.cols:
                bases[i] = x*kernel[:x.cols, :]
                break
            if kernel.cols < y.cols:
                bases[j] = y*kernel[x.cols:, :]
                break
        else:
            break
    maps = {}
    for i, j, a, b, indices in constraints:
        mat, parameters = (a*bases[i]).gauss_jordan_solve(b*bases[j])
        if parameters.rows or mat.rows != mat.cols or mat.det() == 0:
            raise ArithmeticError("inconsistent stabilized table")
        maps.update((e, mat) for e in indices)
    readings = []
    for n, basis in zip(dims, bases):
        mono = sp.Matrix([_monomials(sp.symbols(f"x:{n}"), degree)])
        readings.append(tuple(mono*basis))
    return tuple(readings), maps

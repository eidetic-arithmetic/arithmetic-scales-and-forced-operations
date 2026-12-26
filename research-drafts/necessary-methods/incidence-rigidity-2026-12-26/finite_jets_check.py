"""Exact checks for finite-jets.tex. Run with leancap-run python3 -B finite_jets_check.py."""

from math import comb
from itertools import accumulate
import sympy as sp


def program(d, h):
    p = [2*d+2+(2*d+3)*i for i in range(1, h+1)]
    shift = sp.zeros(d)
    for i in range(d-1):
        shift[i+1, i] = 1
    U = shift.col_join(sp.ones(h, 1)*sp.eye(d)[-1, :])
    V = sp.eye(d)
    last = sp.zeros(d, 1)
    for total in accumulate(p):
        nxt = sp.Matrix([(-1)**(j-1)*comb(total, j) for j in range(d, 0, -1)])
        V = V.row_join(nxt-last)
        last = nxt
    C = U*V
    assert C.rank() <= d
    x = sp.Symbol("x")
    T = sp.eye(d+h) + x*C
    for j in range(1, d+h+1):
        expected = sum(comb(sum(p[:max(0, j-d)]), i)*x**i for i in range(d+1))
        assert sp.expand(T[:j, :j].det(method="berkowitz") - expected) == 0
    return p, C


def factors(d, p, C, a, b):
    """F(a), H(b) in the polynomial replacement, built as outer products."""
    r, K = d+len(p), 2*d+1
    E = sp.eye(r)
    F, H = sp.zeros(r, 0), sp.zeros(0, r)

    def add(col, row):
        nonlocal F, H
        F = F.row_join(col)
        H = H.col_join(row)

    for i in range(d-1):
        add(E[:, i+1], E[i, :])
    for i in range(d):
        add(a**i*E[:, i], sp.Matrix([[0]*d + [b**(i+pj)*C[i, d+j]
                                                       for j, pj in enumerate(p)]]))
    for i in range(K+1):
        coeff = (-1)**i * sum(comb(d+j, j)*comb(j, i) for j in range(i, K+1))
        add(sp.Matrix([0]*d + [coeff*a**(pi-2*d-2-i) for pi in p]),
            b**i * E[d-1, :])
    add(sp.Matrix([0]*d + [a**(pi-1) for pi in p]),
        sp.Matrix([[0]*d + [pj*b**(pj-1) for pj in p]]))
    assert F.cols == H.rows == 4*d+2
    return F, H


def check_product(n, d, p, C, a, b, u, v):
    """Build the separated factors at independent inputs and multiply."""
    l, r = 4*d+2, d+len(p)
    F, H = factors(d, p, C, a, b)
    top, bottom = sp.eye(l+r)[:, :l], sp.eye(l+r)[:, l:]
    q = (a+b)/sp.Integer(2) + sum(i*j for i, j in zip(u, v))
    D1 = sp.diag(*([1]*d + [a**i for i in p]))
    D2 = sp.diag(*([1]*d + [b**i for i in p]))
    P, B = top, top.T

    def add(col, row):
        nonlocal P, B
        P = P.row_join(col)
        B = B.col_join(row)

    for i, j in zip([a, 1, *u], [sp.Rational(1, 2), sp.Rational(b, 2), *v]):
        add(i*top, j*H*bottom.T)
        add(-i*bottom*F, j*top.T)
    add(bottom*D1, D2*bottom.T)
    add(-a*bottom*F, b*H*bottom.T)
    assert P.cols == B.rows == r+(2*n+6)*l
    M = sp.BlockMatrix([[sp.eye(l), q*H], [-q*F, D1*D2-a*b*F*H]]).as_explicit()
    assert P*B == M
    small = D1*D2 + (q**2-a*b)*F*H
    assert M.det(method="domain-ge") == small.det(method="domain-ge")
    return small.det(method="domain-ge")


def convolution(A, B, cap):
    return [sum((A[i]*B[j-i] for i in range(j+1)), sp.zeros(A[0].rows, B[0].cols))
            for j in range(cap+1)]


def unit_ldu(d, p, C):
    """Compute the two unit triangular series independently by coefficient recursion."""
    r = C.rows
    L, U = [sp.eye(r)], [sp.eye(r)]
    D = [sp.diag(*[comb(i, j) for i in [0]*d+p]) for j in range(d+1)]
    for m in range(1, d+1):
        L.append(sp.zeros(r))
        U.append(sp.zeros(r))
        known = convolution(convolution(L, D, m), U, m)[m]
        remainder = (C if m == 1 else sp.zeros(r)) - known
        assert all(remainder[i, i] == 0 for i in range(r))
        L[m] = remainder.lower_triangular()
        U[m] = remainder.upper_triangular()
    return L, U


def check_jets(d, p, C):
    """Check all transverse coefficients, with y=u.v of weight two.

    The entries are homogeneous under simultaneous dilation of tau, sigma
    and y, so setting tau=1 preserves every scalar coefficient.
    """
    K, r = 2*d+1, C.rows
    z, y = sp.symbols("delta y")
    b = 1+z
    g = (1+z/2+y)**2-b
    q = 1+z/2+y
    F, H = factors(d, p, C, sp.Integer(1), b)
    A = [i+1 for i in range(d)] + [0]*len(p)
    B = [-i-1 for i in range(d)] + p
    L, U = unit_ldu(d, p, C)

    def truncate(f):
        return sum(c*z**a*y**b0 for (a, b0), c in sp.Poly(f, z, y).terms() if a+2*b0 <= K)

    def term(j, exponent):
        series = sum(sp.binomial(exponent-j, s)*z**s for s in range(K-2*j+1))
        return truncate(g**j*series)

    def change(entries, left):
        def at(i, j):
            exponent = A[i]-A[j] if left else B[j]-B[i]
            return sum(T[i, j]*term(k, exponent)
                       for k, T in enumerate(entries) if T[i, j])
        return sp.Matrix(r, r, at)

    lower, upper = change(L, True), change(U, False)
    D = sp.diag(*([1]*d+[truncate(q**(2*i)) for i in p]))
    got = (lower*D*upper).applyfunc(truncate)
    want = sp.diag(*([1]*d+[b**i for i in p])) + g*F*H
    assert got == want.applyfunc(truncate)
    # The polynomial at tau=sigma=1 has a first determinant error of
    # exactly degree d+1 in y, hence weight 2d+2.
    actual = (sp.eye(r)+(2*y+y**2)*C).det(method="berkowitz")
    error = sp.Poly(actual-(1+y)**(2*sum(p)), y)
    assert all(error.nth(j) == 0 for j in range(d+1))
    assert error.nth(d+1) == -(2**(d+1))*comb(sum(p), d+1)


def check_interpolation():
    """Independent first order Hermite interpolation in both projections."""
    t = sp.Symbol("t")
    points = [(0, 2, 3), (1, -1, 2), (-3, 0, -1), (7, 6, 0)]
    f, g = 0, 0
    for a, b, z in points:
        w = -z-a*b
        for sites, point, value, slope, left in (
            ([p[0] for p in points], a, -z, b, True),
            ([p[1] for p in points], b, -w, a, False),
        ):
            product = sp.prod((t-j)**2 for j in sites if j != point)
            selector = product*sp.invert(product, (t-point)**2)
            term = selector*(value+(t-point)*slope)
            if left:
                f += term
            else:
                g += term
    for a, b, z in points:
        assert sp.expand(f.subs(t, a)+z) == 0
        assert sp.expand(g.subs(t, b)-z-a*b) == 0
        assert f.diff(t).subs(t, a) == b and g.diff(t).subs(t, b) == a


def check_compact(d, p, C):
    """Build the five groups explicitly using two labels and a width-l crossing."""
    l, r = 4*d+2, d+len(p)
    groups = 5*l
    for u, v, z, w in [([1, 2], [0, -1], 3, -2), ([0, 1], [2, -1], 1, 1)]:
        a, b = 2*z, 2*w
        q = z+w+u[0]*v[0]+u[1]*v[1]
        F, H = factors(d, p, C, a, b)
        B1, C1 = u[0]+v[1], v[0]+u[1]
        A0 = z+w-u[0]*u[1]-v[1]*v[0]
        assert A0+B1*C1 == q
        gate = sp.eye(groups)
        for i, j, coeff in [(1, 0, C1), (2, 0, A0), (2, 1, B1),
                            (3, 2, C1), (4, 2, A0), (4, 3, B1)]:
            gate[i*l:(i+1)*l, j*l:(j+1)*l] = -coeff*sp.eye(l)
        rhs = H.col_join(sp.zeros(4*l, r))
        out = sp.zeros(r, 4*l).row_join(F)
        D = sp.diag(*([1]*d+[(a*b)**i for i in p]))
        assert gate.det() == 1
        assert D-a*b*F*H+out*gate.inv()*rhs == D+(q**2-a*b)*F*H


if __name__ == "__main__":
    for d, h in [(1, 2), (2, 3), (3, 3)]:
        p, C = program(d, h)
        check_jets(d, p, C)
        check_compact(d, p, C)
        det = check_product(2, d, p, C, 1, 1, [1, 0], [-1, 2])
        assert det == (-1)**d*comb(sum(p)-1, d)
        assert check_product(2, d, p, C, 1, 1, [0, 0], [0, 0]) == 1
        check_product(3, d, p, C, 2, 5, [1, 2, -3], [-2, 1, 3])
        print(f"d={d}, h={h}, all jets through {2*d+1}, incidence determinant {det}")
    check_interpolation()
    print("common Hermite comparison and five-group checks passed")

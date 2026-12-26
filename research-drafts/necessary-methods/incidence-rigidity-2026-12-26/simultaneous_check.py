"""Exact checks for simultaneous.tex. Run with leancap-run python3 -B simultaneous_check.py."""

import sympy as sp

x, y, t = sp.symbols("x y t")
zero = {x: 0, y: 0}


def jet(F):
    """Value, two tangent derivatives and frozen mixed derivative."""
    return tuple(G.subs(zero, simultaneous=True).applyfunc(sp.cancel)
                 for G in (F, F.diff(x), F.diff(y), F.diff(x, y)))


def equal(A, B):
    assert A.shape == B.shape
    assert all(sp.cancel(entry) == 0 for entry in A - B)


def check_gates():
    # Width one, both orientations used. The two unwanted products
    # are local to different parties.
    u1, u2, v1, v2, z, w = sp.symbols("u1 u2 v1 v2 z w")
    F = z + w - u1*u2 - v2*v1 + (u1+v2)*(v1+u2)
    assert sp.expand(F - z - w - u1*v1 - u2*v2) == 0
    assert sp.expand((u1+v2)*(v1+u2) - (u1*v1 + u2*v2)) != 0
    # The generic formula is tested with a nonconstant inverse and
    # with a pole at t=0. Here x,y are independent frozen increments.
    A = sp.Matrix([[x**2 + y, x-y], [x, y**3]])
    B = sp.Matrix([[1+x, 3-y], [x+y, 2+x**2]])
    C = sp.Matrix([[y+x**3, 2-x], [2+y, x+y**2]])
    D = sp.Matrix([[t+x+y, x-y], [2*x+3*y, 1+x-y]])
    assert D.det().subs(zero) == t
    T = D.inv()*C
    _, bx, by, _ = jet(B)
    d, dx, dy, _ = jet(D)
    _, tx, ty, _ = jet(T)
    S = jet(B)[0]*d.inv()
    actual = jet(A+B*T)[3]
    forward = (bx-S*dx)*ty
    reverse = (by-S*dy)*tx
    equal(actual, forward + reverse)
    assert forward != sp.zeros(2) and reverse != sp.zeros(2)


def split(M, left):
    """Factor a polynomial matrix through the left monomial basis."""
    cols = {}
    for i in range(M.rows):
        for j in range(M.cols):
            for mon, coeff in sp.Poly(M[i, j], *left).terms():
                if coeff == 0:
                    continue
                key = (i, mon)
                cols.setdefault(key, [0]*M.cols)[j] = coeff
    P = sp.zeros(M.rows, len(cols))
    for k, (i, mon) in enumerate(cols):
        P[i, k] = sp.prod(v**d for v, d in zip(left, mon))
    B = sp.Matrix(list(cols.values()))
    equal(P*B, M)
    return P, B


def check_contacts():
    u, r, z, v, s, w = sp.symbols("u r z v s w")
    q = z + w + u*v + r*s
    degrees = [0, 1, 2, 2, 4]
    h = len(degrees)
    L, R = sp.eye(h), sp.eye(h)
    # Both bases move in both sets of variables. The first column
    # creates a forbidden pole if one rescales the original rows.
    L[1, 0], L[2, 0], L[4, 0] = u*v, u*s, r*v+u*s
    L[3, 1], L[4, 2] = z*v, w*r
    R[0, 1], R[1, 3], R[2, 4] = r*s, u*v, v+z
    M = L*sp.diag(*(q**e for e in degrees))*R
    P, B = split(M, (u, r, z))
    N = P.cols
    assert not any(p.has(v, s, w) for p in P)
    assert not any(b.has(u, r, z) for b in B)
    recovered = sp.zeros(0, N)
    for e in sorted(set(degrees) - {0}):
        ell = sum(d < e for d in degrees)
        count = degrees.count(e)
        P1, P2 = P[:ell, :], P[ell:, :]
        B1 = B[:, :ell]
        pivot = M[:ell, :ell]
        # Verify the inverse used in the system independently by
        # multiplying its proposed block solution by the coefficients.
        inverse = (R[:ell, :ell].inv()
                   *sp.diag(*(q**(-d) for d in degrees[:ell]))
                   *L[:ell, :ell].inv())
        equal(pivot*inverse, sp.eye(ell))
        coeff = (M[ell:ell+count, :ell]*inverse).applyfunc(sp.cancel)
        W = P2[:count, :] - coeff*P1
        equal(W*B1, sp.zeros(count, ell))
        equal(W*B, q**e*R[ell:ell+count, :])
        recovered = recovered.col_join(W)
    E = sp.diag(*degrees[1:])
    H = R[1:, :]
    Q = sp.diag(*(q**e for e in degrees[1:]))
    equal(recovered*B, Q*H)
    # Change the representatives inside the specified row module.
    K = sp.zeros(h-1, h)
    K[0, 0], K[1, 0], K[2, 3], K[3, 1] = u+s, 2, v, z
    lifted = recovered + Q*K*P
    residual = H + K*M
    equal(lifted*B, Q*residual)
    # At this base point u,r,v,s are nonzero, so using unfrozen
    # iterated tangent fields would give the wrong mixed derivative.
    for i in range(2):
        for j in range(2):
            pt = {u: 1+int(i == 0)*x, r: 2+int(i == 1)*x,
                  v: 3+int(j == 0)*y, s: 4+int(j == 1)*y,
                  z: t-11-(3+i)*x, w: -(1+j)*y}
            assert sp.expand(q.subs(pt) - t - int(i == j)*x*y) == 0
            val = lambda A: A.subs(pt, simultaneous=True)
            H0 = jet(val(residual))[0]
            J = sp.zeros(1, h-1).col_join(H0[:, 1:].inv())
            equal(H0*J, sp.eye(h-1))
            B0, _, By, _ = jet(val(B))
            _, Wx, _, Wxy = jet(val(lifted))
            mixed = jet(val(Q*residual))[3]
            equal(mixed, Wxy*B0 + Wx*By)
            scale = E.inv()*sp.diag(*(t**(1-e) for e in degrees[1:]))
            result = (scale*mixed*J).applyfunc(sp.cancel)
            equal(result.subs(t, 0), int(i == j)*sp.eye(h-1))
            if (i, j) == (0, 1):
                # The raw fourth-order row has lower-order leakage.
                raw = jet(val(M))[3][4, 0]
                assert raw.subs(t, 0) != 0
                # Dropping the mixed response creates a pole here.
                bad = (scale*Wx*By*J).applyfunc(sp.cancel)
                assert any(b.as_numer_denom()[1].subs(t, 0) == 0 for b in bad)
    print(f"checked inner width {N}, orders {degrees}, both mixed channels and all four tangent pairs")


if __name__ == "__main__":
    check_gates()
    check_contacts()

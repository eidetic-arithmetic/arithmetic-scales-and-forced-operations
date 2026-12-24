"""Exact checks for Many rectangles, one list of polynomials (SymPy)."""
from sympy import Matrix, Poly, Rational, eye, symbols, zeros


def singular_directions(r):
    """Each derivative has rank one, but its transported columns span."""
    def at(t):
        col = Matrix([t**i for i in range(r)])
        derivative = col * col.T
        assert derivative.rank() == 1
        moment = Matrix(r, r, lambda i, j: Rational(t**(i+j+1), i+j+1))
        return moment.inv() * derivative[:, 0]

    assert Matrix.hstack(*(at(i+1) for i in range(r))).rank() == r


def zero(matrix):
    assert all(p.expand() == 0 for p in matrix)


def equality(r, k):
    x, a = (Matrix(symbols(f"{c}:{r}")) for c in "xa")
    z, w = (Matrix(symbols(f"{c}:{k}")) for c in "zw")
    t, u = symbols("t u")
    y = Matrix([t, *z])
    # k=1 is the quadratic correction. For k=3 the two generators
    # of the nilpotent space do not commute.
    C = [zeros(k) for _ in x]
    for i in range(k-1):
        C[i % r][i, i+1] = 1
    if k == 3:
        assert C[0]*C[1] != C[1]*C[0]
    M = eye(k) + sum((xi*Ci for xi, Ci in zip(x, C)), zeros(k))
    assert M.det() == 1
    B = Matrix.vstack(*(xi * eye(k) for xi in x)) * M.inv()
    T = Matrix(k, r, lambda i, j: int(i == j))
    h = z if k == 1 else Matrix([zi + t*zi**2 for zi in z])
    F = Matrix.vstack(x*t, B*(h + t*T*x))
    vx, vy = dict(zip(x, a)), dict(zip(y, [u, *w]))
    # Coefficient rank of centered rows, independent of the corner.
    centered = F - F.xreplace(dict.fromkeys(x, 0)) - F.xreplace(dict.fromkeys(y, 0))
    centered += F.xreplace(dict.fromkeys([*x, *y], 0))
    coeffs = [Poly(p, *x, *y).as_dict() for p in centered]
    mons = sorted(set().union(*coeffs))
    assert Matrix([[p.get(m, 0) for m in mons] for p in coeffs]).rank() == r*(k+1)
    R = F - F.xreplace(vx) - F.xreplace(vy) + F.xreplace(vx | vy)
    J = R.jacobian([*x, *y])
    # Symbolic upper bound, followed by exact lower bounds by evaluation.
    D = B - B.xreplace(vx)
    rel = M.xreplace(vx) * M.inv()
    zero(B.applyfunc(lambda p: (Matrix([p]).jacobian(x)*(x-a))[0]) - D*rel)
    change = h - h.xreplace(vy) + (t-u)*T*x
    tangent = rel * change - (t-u) * (h.diff(t) + T*a)
    dz = -h.jacobian(z).inv() * tangent
    # Clear all denominators before testing the vector identity.
    den = h.jacobian(z).det()
    delta = Matrix([*(x-a), u-t, *dz]).applyfunc(lambda p: (p*den).cancel())
    zero(J*delta)
    point = {var: i+1 for i, var in enumerate([*x, *y, *a, u, *w])}
    j = J.xreplace(point)
    assert [j[:, :r].rank(), j[:, r:].rank(), j.rank()] == [r, k+1, r+k]
    print(f"r={r}, s={k+1}: {F.rows} rows, joint rank {r+k}")


if __name__ == "__main__":
    for size in range(1, 9):
        singular_directions(size)
    print("rank-one derivative, full span for r=1 through 8")
    for size in range(1, 4):
        equality(2, size)

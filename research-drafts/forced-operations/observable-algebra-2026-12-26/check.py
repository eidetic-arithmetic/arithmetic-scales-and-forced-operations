"""Run with Python 3 and SymPy. Exact examples, not proofs of the general results."""
import sympy as s

def mult(p, a, b, c):
    return s.Matrix([[a,p*c,p*b],[b,a,p*c],[c,b,a]])

M = mult(2,1,1,1)
N = mult(3,4,3,2)
assert M.det() == N.det() == 1
assert N.inv() == mult(3,-2,0,1)
p = s.Matrix([s.Rational(1,2),0,0])
assert [all(t.is_integer for t in M**i*p-p) for i in range(1,5)] == [False]*3+[True]
x = s.Matrix([8000,6350,5040])
for expected in [[36,29,23],[0,0,0],[-4,-1,3]]:
    assert 8*mult(2,*(x+p)).det() == 1
    x = M**-4*(x+p)-p
    assert list(x) == expected
assert 8*mult(2,*(x+p)).det() == 1
print("Shifted unit: minimum power 4, three exact steps, score 1, final exit.")

t = s.Symbol("t")
f,g = [s.Poly(A.charpoly(t).as_expr(),t,domain=s.QQ) for A in (M,N)]
assert f.is_irreducible and g.is_irreducible and f != g
D = s.diag(M,N)
def at(poly):
    r = s.zeros(6)
    for a in poly.all_coeffs():
        r = r*D+a*s.eye(6)
    return r

assert at(g*s.invert(g,f)) == s.diag(s.eye(3),s.zeros(3))
assert at(f*s.invert(f,g)) == s.diag(s.zeros(3),s.eye(3))
for v,rank in [(s.ones(6,1),6),(s.Matrix([1,0,0,0,0,0]),3)]:
    assert s.Matrix.hstack(*(D**i*v for i in range(6))).rank() == rank
print("CRT recovers both block identities:",f.as_expr(),g.as_expr())
print("Single-input ranks 6 and 3.")

# Nine labels, two triples of visible prescriptions. Solve the original
# equations B_i = (y_i Id - X) phi_si, not just the differences.
def lift(w,scalar):
    u = s.Matrix([1,0])
    if scalar:
        X = s.eye(2)*s.Symbol('x')
    else:
        X = s.Matrix(2,2,s.symbols('x:4'))
    B = s.Matrix(2,2,s.symbols('b:4'))
    eqs = []
    for i,(y,v) in enumerate([(2,u),(3,w)]):
        for phi in [0*v,v,0*v]:
            eqs.extend(B[:,i]-(y*s.eye(2)-X)*phi)
    return s.linsolve(eqs,sorted(X.free_symbols|B.free_symbols,key=str)) != s.EmptySet

for w,answer in [(s.Matrix([1,0]),(False,False)),(s.Matrix([0,1]),(False,True)),
                 (s.zeros(2,1),(True,True))]:
    assert (lift(w,True),lift(w,False)) == answer
print("Graph lifts (scalar, matrix): shared line no/no, independent no/yes, one edge yes/yes.")
for j in range(2,7):
    weight = (j-s.Rational(j+1,7))/2-s.Rational(j+1,7)
    assert (j+1)/weight <= s.Rational(42,5)
    assert s.Rational(6*j-1,7)/weight <= s.Rational(22,5)
print("Septic ratios bounded by 42/5 and 22/5 in dimensions 2 through 6.")

# Section 13. A nonsplit configuration with zero radical.
x1,x2,y1,y2,z,a = s.symbols("x1 x2 y1 y2 z a")
v = s.Matrix([x1,x2,y1,y2,z])
C = z*(x1*y2-x2*y1)
assert s.expand(C.subs({x1:x1+a*y1,x2:x2+a*y2})-C) == 0
grad = s.Matrix([s.diff(C,u) for u in v])
mon = [s.Poly(i,*v) for i in grad]
assert s.Matrix([[g.coeff_monomial(i*j) for i in v for j in v] for g in mon]).rank()==5
for sign in [-1,1]:
    point = {x1:sign*y1,x2:sign*y2,z:0}
    assert grad.subs(point) == s.zeros(5,1)
    assert grad.jacobian(v).subs(point).rank() == 2
print("Nonsplit determinant cubic: radical 0, graph kernel dimension 3, exact shear symmetry.")

# Three graded pieces. Recover centered graphs after a change of coordinates
# involving both adjacent shears and a nonzero cross term.
from itertools import combinations
eye = s.eye(9)
sites = []
for j in range(3):
    for sign in [-1,1]:
        cols = [3*i+j for i in range(3)]
        F = eye[:,cols]
        F[(j+1)%3,1] = sign
        F[3+(j+1)%3,2] = 2*sign
        F[(j+2)%3,2] = 3*sign
        sites.append((cols,F))
U = eye.copy()
U[0,4],U[4,8],U[0,8],U[1,7] = 3,5,-1,4
def graph(M,cols):
    return M*M[cols,:].inv()-eye[:,cols]
def errors(U):
    return [(cols,graph(U*F,cols)) for cols,F in sites]
for gap in [1,2]:
    L = s.zeros(9)
    for i,j in combinations(range(9),2):
        if j//3-i//3 != gap:
            continue
        values = [D[i,cols.index(j)] for cols,D in errors(U) if j in cols and i not in cols]
        if values:
            L[i,j] = sum(values)/len(values)
    U = (eye+L).inv()*U
    total = sum((D*eye[:,cols].T for cols,D in errors(U)),s.zeros(9))
    assert all(total[i,j] == 0 for i,j in combinations(range(9),2) if j//3-i//3<=gap)
print("Three-layer graph normalization: zero total in gaps 1 and 2 after common shears.")

# Compare height exponents and the clipping/gap estimate in examples.
pairs = [(r,0) for r in range(1,6)]+[(6,1)]
def ratios(r,b):
    e = s.Rational(r-b,2)-b
    return ((r+1)/e,(r-b)/e)
p,q = map(max,zip(*(ratios(*pair) for pair in pairs)))
assert (p,q)==(s.Rational(14,3),s.Rational(10,3))
assert p<s.Rational(42,5) and q<s.Rational(22,5)
print("Shifted septic exponents over all possible affine dimensions:",p,q)

# For a primitive plane in dimension 2 the Hom generator in the moving
# norm has length |det G|/||Gv||^2. Check by two different computations.
for t in (2,8,32):
    G = s.diag(1/s.Integer(t),t**2)*s.Matrix([[1,0],[-2,1]])
    v,w = s.Matrix([1,2]),s.Matrix([0,1])
    u,r = G*v,G*w
    proj = r-u*(u.dot(r)/u.dot(u))
    assert proj.norm()/u.norm()==abs(G.det())/u.dot(u)==t**3
print("Grassmannian derivative on a primitive line: gap t^3 at scales 2, 8, 32.")

# §§19–20. Compare rational subtraction on the elliptic example with
# homogeneous polynomial instructions, then check the sharp periodic family.
from math import comb


def chord(p, q):
    x, y = p
    z, w = q
    slope = (3*x*x/(2*y)) if p == q else (y-w)/(x-z)
    u = slope*slope-x-z
    return u, slope*(x-u)-y


def subtract_projectively(u, v, w):
    # slope = (v+5w)/(u-3w), common output denominator (u-3w)^3 w.
    m, n = v+5*w, u-3*w
    a = m*m*w-(u+3*w)*n*n
    return n*a, m*(u*n*n-a)-v*n**3, w*n**3


point = start = (s.Integer(3), s.Integer(5))
for i in range(2, 18):
    prev = point
    point = chord(prev, start)
    assert point[1]**2 == point[0]**3-2
    a, b0, c0 = subtract_projectively(*point, s.Integer(1))
    assert c0 and (a/c0, b0/c0) == prev
print("Elliptic multiples: 16 exact steps by homogeneous polynomial subtraction.")

periods = 0
for a in range(2, 22):
    for r in range(1, 26):
        assert (comb(r+a, r) > a**r+1) == (a == 2 and r in [2, 3])
        assert all(h+a**(r-h) <= a**r for h in range(r+1))
for b0 in range(1, 4):
    for d in range(2, 5):
        a = b0*d
        for r in range(1, 5):
            period = a**r
            seen = set()
            for k in range(period):
                # Exact phases as exponents modulo a^r. Coordinate order i,j.
                phases = [[j*k*a**i % period for j in range(1,b0+1)] for i in range(r)]
                assert all((row[j]-row[0]-row[j-1]) % period == 0
                           for row in phases for j in range(1, b0))
                assert all(d*phases[i][-1] % period == phases[i+1][0]
                           for i in range(r-1))
                assert d*phases[-1][-1] % period == 0
                seen.add(phases[0][0])
            assert len(seen) == period
            periods += 1
print("Sharp (bd)^r bound: 500 dimension checks and", periods, "full periods.")

# §§21–22. Use the rank-three matrix from the original example.
support = s.diag(s.eye(3), s.ones(1,3))
assert support.shape == (4, 6) and support.rank() == 4
column = s.Matrix([1,0,0])
t = s.Symbol('t')
for power in [2, 3, 7]:
    for h0 in [1, 2, 5]:
        comparison = s.diag(M**(power*h0), M**h0)
        readings0 = s.Matrix.vstack(*(support*comparison**j for j in range(6)))
        assert readings0.rank() == 6
        p1 = s.Poly((M**h0).charpoly(t).as_expr(), t)
        p2 = s.Poly((M**(power*h0)).charpoly(t).as_expr(), t)
        assert p1.is_irreducible and p2.is_irreducible and p1 != p2
    prev = s.Matrix.vstack(column, column)
    update = s.diag(M**-power, M**-1)
    for j in range(1, 41):
        current = s.Matrix.vstack(M**(power*j)*column, M**j*column)
        assert update*current == prev
        assert mult(2, *current[3:])**power == mult(2, *current[:3])
        assert mult(2, *current[3:]).trace() == 3*current[3]
        prev = current
    # Swapping the first two phases of product-one triples loses a pair.
    phases = (1, 4, -5)
    swapped = (4, 1, -5)
    order = 3*power
    assert sum(phases) == 0 and phases[0] % order != swapped[0] % order
    assert sorted(phases) == sorted(swapped)
    assert all((u-v)*power % order == 0 for u,v in zip(phases, swapped))
print("Cubic trace and powers: 9 full recoveries, 120 inverse steps, 3 lost pairs.")

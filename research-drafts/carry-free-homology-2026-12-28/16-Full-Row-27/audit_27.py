"""Independent tests for the Full-Row-27 audit. Python 3 and SymPy 1.14.

No import of check_series. Graphs use residue order at every divisor.
The separate unit-pivot calculation uses the earlier check_07 routines.
Run from this directory with python3 -B audit_27.py.
"""
from itertools import combinations_with_replacement
from pathlib import Path
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "independent-checks"))
from check_07 import G, elim, letter

t = sp.Symbol("t")


def divisors(a):
    return [3**b << k for b in range(4) for k in range(a + 1)]


def triples(headers, a):
    # The third suffix is forced by the other two. No digit recursion.
    n = 1 << a
    ds = divisors(a)
    for x in range(n):
        for y in range(n - x):
            v = (n*headers[0]+x, n*headers[1]+y, n*headers[2]+n-1-x-y)
            if all(sum(w % d for w in v) == d-1 for d in ds):
                yield v


def prefixes():
    got = {}
    for h in combinations_with_replacement(range(1, 27), 3):
        if sum(h) != 26:
            continue
        front = {tuple(v >> 1 for v in u) for u in triples(h, 4)}
        if front:
            got[h] = front
    assert list(got) == [(1,3,22),(1,7,18),(1,9,16),(1,12,13),
                         (2,6,18),(3,9,14),(3,10,13),(4,9,13)]
    A,B,C,D,E,F,G0,H = got.values()
    assert A == {(8,27,180)} and C == {(8,72,135)}
    assert all(x//4 == 3 and y//4 == 14 and z//4 == 36 for x,y,z in B)
    assert all(y < 100 and z >= 108 for x,y,z in D)
    assert all(z >= 108 for x,y,z in H)
    assert all((x == 27 or x//4 == 7) and (z//4 == 28 or z == 116) for x,y,z in F)
    assert all(x < 28 and y < 84 and z >= 108 for x,y,z in G0)
    assert {tuple(v >> 2 for v in u) for u in triples((3,14,9),5)} == {
        (27,116,72),(28,115,72),(29,114,72)}
    print("direct three-bit restrictions and two-branch test passed")


def groups(edges):
    # Count successful unions also on a bipartite set of component names.
    parent = {}
    def root(x):
        while x in parent:
            x = parent[x]
        return x
    for u, v in edges:
        i, j = root(u), root(v)
        if i != j:
            parent[i] = j
    return root, len(parent)


def initial(a):
    n, ds = 1 << a, divisors(a)
    columns = {}
    for h in range(15):
        r = [[(h*n+x) % d for d in ds] for x in range(n)]
        def comparable():
            for y in range(n):
                x = y
                while x:
                    x = (x-1) & y
                    if all(i <= j for i,j in zip(r[x],r[y])):
                        yield x,y
        root, _ = groups(comparable())
        columns[h] = [root(x) for x in range(n)]
    counts = [len(set(columns[h])) for h in range(14)]
    p = len(set(columns[8][3*n//4:])) if a >= 2 else 0
    edges = {((3,columns[3][x%n]), (14,columns[14][y%n]))
             for x,y,z in triples((3,14,9),a)}
    _, e = groups(edges)
    return counts + [p,e,len({u for u,v in edges}),len({v for u,v in edges})]


def solve():
    # M(t) times the column of 18 ordinary generating functions is
    # supported below degree 8. Assemble M by rows, including all lags.
    eye = sp.eye(18)
    k = [eye.row(min(i,26-i)) for i in range(27)]
    p,e,l,r = [eye.row(i) for i in range(14,18)]
    rows = [(1-t)*k[0]]
    for i in range(1,13):
        if i == 6:
            row = k[6] - t**2*k[1] - 2*t*k[0]
        else:
            row = k[i] - t*(k[2*i]+k[2*i+1])
            if i in (8,11):
                row += t**2*p
            if i == 9:
                row += t**2*r
        rows.append(row)
    rows += [(1-t)*k[13], (1+t**2)*p-t**2*k[8]-t*k[0],
             (1-t**2)*e-t**3*k[8], l-t*k[0]-t**2*r, r-t**3*k[8]-t**2*l]
    M = sp.Matrix.vstack(*rows)
    seed = sp.Matrix([initial(a) for a in range(8)]).T
    Y = seed*sp.Matrix([t**a for a in range(8)])
    def cut(f, n):
        return sp.rem(sp.expand(f), t**n, t)
    rhs = (M*Y).applyfunc(lambda f: cut(f,8))
    assert M.subs(t,0) == eye
    print("determinant",sp.factor(M.det(method="domain-ge")))
    X = M.inv(method="DM") * rhs
    X = X.applyfunc(sp.cancel)
    assert (M*X-rhs).applyfunc(sp.cancel) == sp.zeros(18,1)
    # g_{a+1}-g_a from a=6, with constants via K0.
    w = sum((k[h] for h in (1,3,4,5,7,9,10,11,12)),sp.zeros(1,18))
    w += -2*k[0]-t*e+t*k[6]-t**3*k[8]-t*p
    small = 2*t**2+9*t**3+30*t**4+66*t**5+137*t**6
    low = cut((1-t)*small-t*(w*Y)[0],7)
    ghosts = sp.cancel((low+t*(w*X)[0])/(1-t))
    P = [1,-1,-1,0,-2,1,0,-2,1,-1,1,2,-2,-1,5,-1,2,-1]
    N = [0,0,2,3,5,-7,-5,4,-7,7,-3,-8,2,-7,32,-20,-35,45,5,-32,38,-16,-12,14,-1,-5,2]
    poly = lambda a: sum(v*t**i for i,v in enumerate(a))
    assert sp.cancel(ghosts*(1-t)**3*(1+t)*poly(P)-poly(N)) == 0
    assert sp.expand(M.det(method="domain-ge") - (1-t)**3*(1+t)**2*(1+t**2)*poly(P)) == 0
    assert low == -7*t-9*t**2-5*t**3-2*t**4
    print("low correction",low)
    print("ghost numerator and denominator verified as a rational identity")
    nine = t**2*(1+t**2)*(1+t+2*t**2+t**3)/((1+t)*(1-t-t**3))
    relations = t**5*(2+3*t+t**2+2*t**3+t**4)/((1+t)*(1-t-t**3))
    births = sp.cancel((1-t)**2*ghosts-2*nine+relations)
    print("reduced birth denominator",sp.factor(sp.denom(births)))
    print("reduced birth numerator",sp.numer(births))
    for f, order in ((ghosts,21),(births,22)):
        u,v = sp.fraction(sp.cancel(f))
        assert sp.degree(v,t) == order
        for prime in (2,3,5,7,11,13,17,19,23,29,31,37,41):
            U,V = (sp.Poly(z,t,modulus=prime) for z in (u,v))
            if V.degree() == order and U.gcd(V).degree() == 0:
                print("minimal eventual order", order, "coprime modulo",prime)
                break
        else:
            raise AssertionError("no modular certificate")
    return ghosts,births


def direct(ghosts,births):
    # Independent of the graph and homological calculation, present
    # the quotient by all four parent maps over the integers at once.
    gs,bs = [sp.series(f,t,0,10).removeO().expand() for f in (ghosts,births)]
    for a in range(10):
        n = 27 << a
        rank = len(G(n)[1])
        images = (row for p in (2,3) if n%p == 0 for v in (0,1)
                  for row in letter(n,p,v,G(n//p)[1]))
        b = rank - len(elim(images))
        assert (rank,b) == (gs.coeff(t,a),bs.coeff(t,a))
        print(a,rank,b,flush=True)


if __name__ == "__main__":
    prefixes()
    direct(*solve())

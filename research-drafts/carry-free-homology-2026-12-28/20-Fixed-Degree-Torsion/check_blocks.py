"""Local checks for 19 and 20. Test only binary and ternary conditions and signs."""
from itertools import combinations
from math import prod

assert __debug__


def root(x, d):
    a, b = 0, x+1
    while b-a > 1:
        c = (a+b)//2
        if c**d <= x:
            a = c
        else:
            b = c
    return a


def higher_odd(x, y):
    return x//y + 1 + (x//y) % 2


def compatible(x, y, three=True):
    if x & y:
        return False
    while y and three:
        if x % 3 + y % 3 >= 3:
            return False
        x >>= 1
        y >>= 1
    return True


def products(values):
    return [prod(c) for k in range(len(values)+1) for c in combinations(values, k)]


def verify(d, h):
    # Two overlapping allowed sets. Odd representatives need not be prime.
    H = 8*d + 8
    L = 3*H
    D = 100*L
    B = 1 << D
    Q = B-1
    r = d+3
    vertices = tuple(range(r))
    allowed = (vertices[:d], vertices[-d:])
    bits = [1]*r
    marks = {}
    for a, F in enumerate(allowed):
        top = H-1-2*d*a
        marks[F] = top
        for i, v in enumerate(F):
            bits[v] += 3 << (top-2*i-1)
    beta_scaled = sum(1 << (d*L-2*i) for i in range(d))
    floor = root(beta_scaled, d)
    P = [(floor >> H << H) + (i+1)*(1 << H) + bits[i] for i in vertices]
    sets = list(combinations(vertices, d))
    S = {F: prod(P[i] for i in F) for F in sets}
    for F, top in marks.items():
        R = D+d*L-top
        for G, s in S.items():
            word = (s*Q) >> R
            assert word == sum(1 << (top-2*i) for i in range(d))
            assert compatible(s*Q, word) == (F == G)
        assert (prod(sorted(P)[1-d:])*Q) >> R == 0
    print('size', d, 'sets', len(S), 'paired comparisons', len(allowed)*len(S))
    total = 0
    for V in combinations(P, d+1):
        v = prod(V)
        for delta in (1, 3):
            level = (6 if delta == 1 else 4) if d == 3 else h
            k = (d+3)*L
            b = higher_odd(delta << (L+level+k), v)
            c = (1 << (2*L))-delta
            if (-c*v*pow(delta, -1, 1 << (L+level+1))) >> (L+level) & 1:
                c += 1 << (L+level)
            for s in S.values():
                low = (s*b*Q) >> (D+k)
                assert not compatible(s*c*Q, low)
            for u in products(V):
                low = (u*b*(Q//delta)) >> (D+k)
                assert compatible(u*c*(Q//delta), low, False)
                if u == v:
                    assert low == 1 << (L+level)
                total += 1
    print('old prime three, reduced comparisons', total)
    # The two pieces of the exterior-extension block after multiplication.
    t, others = P[0], P[1:]
    k = prod(P).bit_length()+2
    while not (((3 << k)//t) & 1):
        k += 1
    g = k+10
    E = higher_odd(3 << (k+g), t)
    W = 2*k+10
    c = (1 << (W+20)) + (-3*pow(t, -1, 1 << W)) % (1 << W)
    assert ((E-1) >> g) & 1 and (c << g) > E
    for u in products(others):
        for delta in (1, 3):
            y = (t*u*E*(Q//delta)) >> (D+g)
            assert y == ((3//delta)*u) << k
            assert compatible(t*u*c*(Q//delta), y, delta == 1)
    print('exterior comparisons', 2*len(products(others)))


def signs():
    count = 0
    for r in range(5, 12):
        for S in combinations(range(r), 4):
            for i in set(range(r))-set(S):
                left = i-sum(j<i for j in S)+sum(S)
                right = sum(j-(j>i) for j in S)
                assert (left-right-i-len(S)) % 2 == 0
                count += 1
    print('projection signs', count)


signs()
verify(3, None)
verify(6, 5)

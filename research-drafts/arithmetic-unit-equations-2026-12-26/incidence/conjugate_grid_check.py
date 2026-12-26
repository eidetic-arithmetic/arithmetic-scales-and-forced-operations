"""Exact tests of character counts in conjugate-grid.tex."""
from itertools import combinations
from math import prod


def sign(g, a):
    return (-1)**((g & a).bit_count())


def orbit(m, primes):
    """Represent elements of Z[sqrt{d_i}] on squarefree products."""
    n = 1 << m
    mask = range(n)
    one = [1]+[0]*(n-1)
    weights = [prod(p for j, p in enumerate(primes) if (i >> j) & 1) for i in mask]

    def mul(a, b):
        c = [0]*n
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        c[i ^ j] += x*y*weights[i & j]
        return c

    def power24(a):
        a = mul(mul(a, a), a)
        for _ in range(3):
            a = mul(a, a)
        return a

    def support(table):
        out = set()
        for a in range(1, n):
            left, right = one, one
            for g, row in enumerate(table):
                if sign(g, a) == 1:
                    left = mul(left, row)
                else:
                    right = mul(right, row)
            if power24(left) != power24(right):
                out.add(a)
        return out

    xs = [[sign(g, i)*5**(m-i.bit_count()) for i in mask] for g in mask]
    ys = [[b-a for b, a in zip(one, x)] for x in xs]
    assert support(xs) == {1 << i for i in range(m)}
    assert len({tuple(x) for x in xs}) == n
    t = len(support(ys))
    assert 8*(1+t) >= 2**(m//2)
    return t


def signs_check():
    """All pair signs on five bits, with a product extracted after restriction."""
    pairs = list(combinations(range(5), 2))
    count = 0
    for form in range(1 << len(pairs)):
        q = [(-1)**sum((form >> k) & (g >> i) & (g >> j) & 1
                       for k, (i, j) in enumerate(pairs)) for g in range(32)]

        def mixed(u, v):
            return q[u ^ v]*q[u]*q[v]*q[0]

        U, V = range(8), range(0, 32, 8)
        for u in U:
            for v in V:
                for w in V:
                    assert mixed(u, v ^ w) == mixed(u, v)*mixed(u, w)
        for u in U:
            for w in U:
                for v in V:
                    assert mixed(u ^ w, v) == mixed(u, v)*mixed(w, v)
        x = [q[g]*prod(p for j, p in enumerate((2, 3, 5, 7, 11))
                      if (g >> j) & 1) for g in range(32)]
        for u in range(1, 8):
            good = [v for v in V if mixed(u, v) == 1]
            assert len(good) >= 2
            assert all(x[0]*x[u ^ v] == x[u]*x[v] for v in good)
            count += 1
    return count


if __name__ == "__main__":
    print("sign restrictions", signs_check())
    for m in range(1, 6):
        ds = [2, 3, 5, 7, 11][:m]
        print("m, complementary ranks", m, [orbit(m, ps) for ps in
              (ds, [-p for p in ds], [-ds[0]]+ds[1:])])

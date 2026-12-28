"""Blind reconstruction using all admissible residue pairs.

The finite checks require no horizontal exactness assumption. Interpreting
the vertical kernel as full H1 uses the earlier horizontal theorem.
"""

from functools import cache


def sub(x, y, k=1):
    for i, t in y.items():
        u = x.get(i, 0) - k * t
        if u:
            x[i] = u
        else:
            x.pop(i, None)
    return x


def reduce(x, D):
    while hits := D.keys() & x.keys():
        i = max(hits)
        sub(x, D[i], -x.pop(i))
    return x


def elim(rows):
    D = {}
    wait = []
    for x in rows:
        if not reduce(x, D):
            continue
        unit = [i for i, v in x.items() if abs(v) == 1]
        if not unit:
            wait.append(x)
            continue
        i = max(unit)
        s = -x.pop(i)
        D[i] = {j: s * v for j, v in x.items()}
    for x in wait:
        if reduce(x, D):
            raise ValueError(x)
    return D


@cache
def div(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def direct(n):
    for d in div(n):
        yield {d: 1}
    for x in range(1, n // 2 + 1):
        bounds = [(d, d - x % d) for d in div(n)[1:-1] if x % d]
        for y in range(x, n - x):
            if all(y % d < b for d, b in bounds):
                yield {x + y: 1, x: -2} if x == y else {x + y: 1, x: -1, y: -1}


def relations(n):
    for d in div(n):
        yield {d: 1}
    ds = div(n)[1:-1]
    full = (1 << n) - 1
    base = {d: full // ((1 << d) - 1) for d in ds}
    for x in range(1, n // 2 + 1):
        mask = (1 << (n - x)) - (1 << x)
        for d in ds:
            if r := x % d:
                mask &= (base[d] << (d - r)) - base[d]
            if not mask:
                break
        while mask:
            y = mask.bit_length() - 1
            mask -= 1 << y
            yield {x + y: 1, x: -2} if x == y else {x + y: 1, x: -1, y: -1}


@cache
def G(n):
    D = elim(relations(n))
    return {0: {}, **{i: reduce({i: 1}, D) for i in range(1, n + 1)}}, sorted(
        set(range(1, n + 1)) - D.keys()
    )


def letter(n, p, V, src):
    if n % p:
        return
    F, _ = G(n // p)
    _, B = G(n)

    def raw(x):
        return F[x // p if V else x % (n // p)]

    C = {}

    def norm(x):
        t = raw(x).copy()
        for d, y in C.items():
            sub(t, y, x // d)
        return t

    for d in div(n):
        C[d] = norm(d)
    out = {i: {} for i in src}
    for j in B:
        for i, k in norm(j).items():
            if i in out:
                out[i][j] = k
    yield from out.values()


@cache
def birth(n):
    D = elim(
        x for V in (0, 1) for x in letter(n, 2, V, G(n // 2)[1] if n % 2 == 0 else [])
    )
    return D, sorted(set(G(n)[1]) - D.keys())


@cache
def vert(n):
    D, B = birth(n)
    E = elim(reduce(x, D) for x in letter(n, 3, 0, birth(n // 3)[1]))
    assert len(E) == len(birth(n // 3)[1])
    return E, sorted(set(B) - E.keys())


def check(a):
    n = 27 * 2**a
    D, B = birth(n)
    E, C = vert(n)
    _, S = vert(n // 3)
    W = elim(reduce(reduce(x, D), E) for x in letter(n, 3, 1, S))
    assert not G(n // 9)[1]
    assert len(S) - len(W) == seq[a]
    print(a, len(G(n)[1]), len(B), len(C), len(S), len(S) - len(W), flush=True)


seq = [0] * 20
for a in range(5, 20):
    seq[a] = (
        seq[a - 2]
        + seq[a - 3]
        + seq[a - 4]
        + [2, 3, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][a - 5]
    )
if __name__ == "__main__":
    for a in range(7):
        for b in range(1, 4):
            n = 3**b * 2**a
            assert sorted(tuple(sorted(row.items())) for row in direct(n)) == sorted(
                tuple(sorted(row.items())) for row in relations(n)
            )
    print("a, G27, horizontal births at 27, quotient by U3, births at 9, kernel")
    for a in range(11):
        check(a)

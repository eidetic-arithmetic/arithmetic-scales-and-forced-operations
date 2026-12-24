"""Check sharp capacities and polynomial ranks independently on small cases."""
from collections import Counter
from itertools import accumulate
from random import Random

from alternation_check import arithmetic, candidates
from retention import capacity, joint, middle, model, retain


def differentiate(rows, sizes, side, k, field, rng):
    """Differentiate the alternating sum directly in the internal vertices."""
    order, mult, add, integer, inv, powers = field
    points = [[rng.randrange(1, order) for _ in range(sizes[(side+i) % 2])]
              for i in range(k+1)]
    basis = {}
    cols = [(i, j) for i in range(1, k) for j in range(len(points[i]))]
    for row in rows:
        partial = Counter()
        for i in range(k):
            m, n = (i, i+1) if (side+i) % 2 == 0 else (i+1, i)
            for a, b, x, y in row:
                u, v = points[m][a], points[n][b]
                t = mult[integer((-1)**i)][mult[powers[x][u]][powers[y][v]]]
                du = mult[t][mult[integer(x)][inv[u]]]
                dv = mult[t][mult[integer(y)][inv[v]]]
                partial[m, a] = add[partial[m, a]][du]
                partial[n, b] = add[partial[n, b]][dv]
        r = [partial[col] for col in cols]
        for j in range(len(cols)):
            if not r[j]:
                continue
            if j not in basis:
                basis[j] = [mult[inv[r[j]]][a] for a in r]
                break
            b = mult[r[j]][integer(-1)]
            r = [add[a][mult[b][c]] for a, c in zip(r, basis[j])]
    return len(basis)+sizes[side]


def check_counts(profiles):
    totals = Counter()
    for a, b in profiles:
        outer = model(a, b)
        # Use only the profile axioms and coordinatewise inequalities.
        best = Counter()
        available = set()
        for c, d in profiles:
            if all(x <= y for pair in ((c, a), (d, b)) for x, y in zip(*pair)):
                best[c[0], d[0]] = max(best[c[0], d[0]], sum(c[1:]))
                available.add((c[0], d[0], sum(c[1:])))
        for p in range(a[0]+1):
            for q in range(b[0]+1):
                value = capacity(a, b, p, q)
                assert value == best[p, q]
                rows = retain(outer, p, q)
                assert len(rows) == value
                assert all(u < p and v < q for i in rows for u, v, _, _ in outer.rows[i])
                totals["budgets"] += 1
                for delta in range(value+1):
                    assert (p, q, delta) in available
                    assert retain(outer, p, q, delta) == rows[:delta]
                    totals["defects"] += 1
        totals["profiles"] += 1
    print(dict(totals))


def check_middle():
    # Same outer ranks, first costs, pairwise intersection ranks and defect.
    # First has an early jump. Second takes a long time on one pair of inputs.
    fast = (2, 2, 2)
    slow = (2, 1, 1, 1, 1)
    for seq in (fast, slow):
        print(seq, middle(seq, seq, 0, 4, 4))
    assert middle(fast, fast, 0, 4, 4) == {2: (0, 0)}
    assert middle(slow, slow, 0, 4, 4) == {2: (0, 0), 3: (0, 0)}
    assert middle((), (2,), 2, 1, 2) == {1: (1, 1)}
    assert middle((1,), (1,), 2, 2, 2, 1) == {1: (1, 1)}
    assert middle((1,), (1,), 2, 2, 2, 0) == {}
    args = slow, slow, 0, 4, 4, 7
    assert list(joint(*args)) == [
        (2, (0, 0), 9), (3, (0, 0), 10), (3, (0, 0), 9)]
    assert list(joint(*args, profile=((2, 1), (1, 1)))) == [(3, (0, 0), 9)]
    assert not list(joint(*args, profile=((2, 1, 1), (1, 1, 1))))
    for h in range(2, 30):
        fast = (h,)*h
        slow = (h,)+(1,)*(h*(h-1))
        x = h*(h-1)+1
        assert max(middle(fast, fast, 0, x, x)) == x-h
        assert max(middle(slow, slow, 0, x, x)) == x-1


def check_ranks(profiles):
    for binary in (False, True):
        rng, field = Random(261224), arithmetic(binary)
        checks = 0
        for a, b in profiles:
            outer = model(a, b)
            for side, seq in enumerate((a, b)):
                stop = sum(bool(i) for i in seq)+1
                for k, n in enumerate(accumulate(seq[:stop]), 1):
                    for _ in range(12):
                        actual = differentiate(outer.rows, (a[0], b[0]), side, k, field, rng)
                        assert actual <= n
                        if actual == n:
                            break
                    else:
                        raise AssertionError((a, b, side, k, n, actual))
                    checks += 1
        print(field[0], "elements,", checks, "endpoint ranks attained")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    cases = list(candidates(8))
    check_counts(cases)
    check_middle()
    check_ranks(cases)

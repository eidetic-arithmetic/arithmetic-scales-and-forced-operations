"""Exhaust the small profiles and differentiate the new polynomial realizations."""
from collections import Counter
from itertools import accumulate
from random import Random

from alternation_check import arithmetic, candidates
from incidence import bounds, construct, normalize, reduced


def jacobian(cells, sizes, side, length, field, rng, weight=1):
    """Direct product rule with optional purely inseparable coordinate changes."""
    order, times, plus, integer, inv, powers = field
    points = [[rng.randrange(1, order) for _ in range(sizes[(side+i) % 2])]
              for i in range(length+1)]
    columns = [(i, j) for i in range(1, length) for j in range(len(points[i]))]
    rows = []
    for u, v in cells:
        grad = Counter()
        # Repeat the same input power at every vertex of a type, and take a
        # common Frobenius root of a whole output when available.
        terms = Counter((t, j) for t, seq in enumerate((u, v)) for j in seq)
        for t, j in terms:
            if j == 0:
                terms[t, j] *= weight
        while order == 128 and not any(e % 2 for e in terms.values()):
            terms = Counter({key: n//2 for key, n in terms.items()})
        for edge in range(length):
            pair = (edge, edge+1) if (side+edge) % 2 == 0 else (edge+1, edge)
            value = integer((-1)**edge)
            for (t, j), exponent in terms.items():
                value = times[value][powers[exponent][points[pair[t]][j]]]
            for (t, j), exponent in terms.items():
                i = pair[t]
                dx = times[times[value][integer(exponent)]][inv[points[i][j]]]
                grad[i, j] = plus[grad[i, j]][dx]
        rows.append([grad[index] for index in columns])
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [times[inv[row[j]]][x] for x in row]
                break
            multiplier = times[integer(-1)][row[j]]
            row = [plus[x][times[multiplier][y]] for x, y in zip(row, pivots[j])]
    return len(pivots)+sizes[side]


def digits(row):
    return "".join(map(str, row))


def table(cases):
    expected = {("12111", "21211"): 12, ("12121", "21212"): 4,
                ("121111", "212111"): 4, ("22111", "22111"): 4,
                ("221111", "221111"): 1, ("22211", "22211"): 1}
    for p in (None, 0, 2, 3, 5, 7):
        left, before, degrees = Counter(), Counter(), Counter()
        for a, b in cases:
            pair = tuple(sorted(map(digits, reduced(a, b))))
            lo, hi, _ = bounds(a, b, 2 if p is None else p, p is None, False)
            if lo < hi:
                before[pair] += 1
                assert (lo, hi) == (3, 4)
            lower, upper, rows = construct(a, b, p)
            degrees[upper] += 1
            if lower < upper:
                left[pair] += 1
            assert lo <= lower <= upper <= hi
            assert upper == max((len(u)+len(v) for u, v in rows), default=0)
        assert before == expected
        assert left == ({("22111", "22111"): 4, ("221111", "221111"): 1} if p == 2 else {})
        print("characteristic", p, "by attained degree", sorted(degrees.items()),
              "unresolved", sum(left.values()))
    for bad in (((1, 0, 1), (1, 1)), ((1, 2), (1, 2)), ((1,), (2, 1)), ((-1,), ())):
        try:
            normalize(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    for d in (1, 5, 6, 100):
        seq = (1,)*(d+1)
        lo, hi, _ = construct(seq, seq)
        assert lo == hi and (d != 100 or hi == 17)


def test():
    cases = list(candidates(8))
    assert len(cases) == 579
    table(cases)
    for binary in (False, True):
        field, rng = arithmetic(binary), Random(241224)
        tests = changed = 0
        for a, b in cases:
            lo, hi, cells = construct(a, b)
            for side, seq in enumerate((a, b)):
                stop = sum(x > 0 for x in seq)+1
                for k, target in enumerate(accumulate(seq[:stop]), 1):
                    for weight in ([1]*8+[8]*8 if binary else [1]*8):
                        rank = jacobian(cells, (a[0], b[0]), side, k, field, rng, weight)
                        assert rank <= target
                        if rank == target:
                            changed += weight > 1
                            break
                    else:
                        raise AssertionError((a, b, k, side, cells, rank, target))
                    tests += 1
        print(field[0], "elements,", tests, "ranks attained,", changed, "reweighted")


if __name__ == "__main__":
    test()

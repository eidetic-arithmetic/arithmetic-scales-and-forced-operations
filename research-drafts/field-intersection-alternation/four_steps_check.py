"""Combinatorial and differential checks of the two-field witnesses."""
from collections import Counter, defaultdict
from itertools import accumulate
from random import Random

from alternation_check import arithmetic, compositions
from four_steps import possible, witness
from incidence import normalize
from retention_check import differentiate


def outer_pairs(limit):
    # Enumerate both profile tails by the common sums, then check the
    # opposite inequalities. Last zero and first zero are implicit.
    table = defaultdict(list)
    for n in range(1, limit):
        for tail in compositions(n):
            table[tuple(sum(tail[i:i+2]) for i in range(0, n, 2))].append(tail)
    for key, tails in table.items():
        for y in tails:
            r = y[0]  # required b2
            if r + sum(key) > limit:
                continue
            for x in tails:
                if any(v > u for row, other in ((x, y), (y, x))
                       for u, v in zip(other+(0,), row[1:])):
                    continue
                for q in (x[0]-1, x[0]):
                    if 1 <= q <= r and q+1+sum(key) <= limit:
                        yield normalize((r,)+x, (q+1,)+y)


def check_counts(limit):
    totals = Counter()
    first_miss = None
    for a, b in outer_pairs(limit):
        r, q = a[0], b[0]-1
        if a[2] < r-q:
            assert not possible(a, b)
            totals["first excluded by termwise test"] += 1
        elif not possible(a, b):
            first_miss = first_miss or (a, b)
            totals["further excluded at step five"] += 1
        else:
            sample = witness(a, b)
            assert len(sample.outer) == sum(a[1:])
            # The actual formulas only use sums of rows with disjoint support.
            assert set(t.v for row in sample.inner for t in row) == set(range(q))
            assert set(t.u for row in sample.inner for t in row) == set(range(r))
            if a[1] == q+1 and b[2] == 1:
                totals["products"] += 1
            else:
                totals["row sums"] += 1
    assert tuple(tuple(i for i in seq if i) for seq in first_miss) == ((2,2,1,1,1),)*2
    print(f"totals at most {limit}", dict(totals))


def check_ranks(limit):
    for binary in (False, True):
        field = arithmetic(binary)
        rng = Random(241226)
        ntests = ncases = 0
        for a, b in outer_pairs(limit):
            if not possible(a, b):
                continue
            ncases += 1
            r, q = a[0], b[0]-1
            sample = witness(a, b)
            for rows, profiles in ((sample.outer, (a, b)), (sample.inner, ((r, q, r-q, 0), (q, r, 0)))):
                dims = tuple(seq[0] for seq in profiles)
                for side, seq in enumerate(profiles):
                    for k, target in enumerate(accumulate(seq), 1):
                        ntests += 1
                        for _ in range(12):
                            n = differentiate(rows, dims, side, k, field, rng)
                            assert n <= target, (a, b, side, k, n, target)
                            if n == target:
                                break
                        else:
                            raise AssertionError((a, b, side, k, n, target))
                        if not seq[k-1]:
                            break
        print(field[0], "elements,", ncases, "pairs,", ntests, "ranks attained")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    check_counts(15)
    check_ranks(11)

"""Changing the corner of a mixed cubic in characteristic two.

For every list of five distinct mixed monomials on two planes, try
zero, infinity on the first axis and infinity on the second, on each
plane. Test monomial independence over the integers, not modulo two.
"""
from collections import Counter
from itertools import combinations, permutations, product


def signs():
    for order in permutations(range(4)):
        inversions = sum(a > b for a, b in combinations(order, 2))
        yield order, (-1)**inversions


SIGNED = list(signs())


def independent(rows):
    for a, b, c, d in combinations(rows, 4):
        if sum(sign*a[i]*b[j]*c[k]*d[l] for (i, j, k, l), sign in SIGNED):
            return True
    return False


def lead(pair, corner):
    # Squares are additive. The translated cross term is
    # x1*x2 + a1*x2 + a2*x1. Divide by the large parameter.
    return pair if pair != (1, 1) else ((1, 1), (0, 1), (1, 0))[corner]


def classify(rows):
    if independent(rows):
        return "origin"
    for i, j in product(range(3), repeat=2):
        if independent([lead(r[:2], i) + lead(r[2:], j) for r in rows]):
            return "moved"
    assert any(not any(column) for column in zip(*rows))
    return "one plane coordinate missing"


def test():
    monomials = [r for r in product(range(3), repeat=4)
                 if sum(r) <= 3 and any(r[:2]) and any(r[2:])]
    assert len(monomials) == 16
    result = Counter(map(classify, combinations(monomials, 5)))
    assert result == {"origin": 4236, "moved": 48, "one plane coordinate missing": 84}
    print(dict(result))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    test()

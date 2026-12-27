#!/usr/bin/env python3
"""Finite checks for nilpotent-products.tex, using exact permutations."""

from itertools import permutations, product
from math import factorial


def mul(a, b):
    return tuple(a[i] for i in b)


def cycle(n, *letters):
    a = list(range(n))
    for i, x in enumerate(letters):
        a[x] = letters[(i+1) % len(letters)]
    return tuple(a)


def parity(a):
    return sum(x > y for i, x in enumerate(a) for y in a[i+1:]) % 2


def powers(x):
    values = set()
    y = x
    while y not in values:
        values.add(y)
        y = mul(x, y)
    return values


def multiply(A, B):
    return {mul(x, y) for x in A for y in B}


def matching_lists(letters):
    if len(letters) <= 1:
        return []
    k = (len(letters)+1)//2
    left, right = letters[:k], letters[k:]
    A, B = matching_lists(left), matching_lists(right)
    B += [[] for _ in range(len(A)-len(B))]
    matching = list(zip(left, right))
    return [matching]+[x+y for x, y in zip(A, B)]+[matching]


def check_routing():
    even_cases = all_cases = 0
    for n in range(2, 8):
        one = tuple(range(n))
        tau = cycle(n, 0, 1)
        reached = {one}
        even = {one}
        for pairs in matching_lists(one):
            block = {one}
            for i, j in pairs:
                block = multiply(block, {one, cycle(n, i, j)})
            reached = multiply(reached, block)
            B = {x for x in block if parity(x) == 0}
            s = next(x for x in block if parity(x))
            C = powers(mul(s, tau))
            Bt = {mul(tau, mul(x, tau)) for x in B}
            for step in (C, B, C, Bt):
                assert all(not parity(x) for x in step)
                even = multiply(even, step)
        assert len(reached) == factorial(n)
        assert even == {x for x in reached if not parity(x)}
        even_cases += len(even)
        all_cases += len(reached)
    return all_cases, even_cases


def check_layers():
    # In A5, V4.C3.C5 covers the group. Test four overlapping
    # intervals on G=A5 x A5. At t=2 the first diagonal is joined
    # by a copy twisted by an outer automorphism. At t=4 the first
    # factor is finished and the second is joined by another copy.
    one = tuple(range(5))
    A = {x for x in permutations(one) if parity(x) == 0}
    V = {one, mul(cycle(5, 0, 1), cycle(5, 2, 3)),
         mul(cycle(5, 0, 2), cycle(5, 1, 3)),
         mul(cycle(5, 0, 3), cycle(5, 1, 2))}
    U = powers(cycle(5, 0, 1, 2))
    W = powers(cycle(5, 0, 1, 2, 3, 4))
    I = {one}
    assert multiply(V, multiply(U, W)) == A
    stages = [I, V, U, W, I, I, I]
    suffixes = [A, A, multiply(U, W), W, I, I, I, I]
    tau = cycle(5, 0, 1)

    def twist(x):
        return mul(tau, mul(x, tau))

    def pi(t, g):
        a, b = g
        values = []
        if 1 <= t <= 3:
            values.append(a)
        if 2 <= t <= 4:
            values.extend([twist(a), b])
        if 3 <= t <= 5:
            values.append(twist(b))
        if 4 <= t <= 6:
            values.append(b)
        return tuple(values)

    orbit = {(one, one)}
    counts = []
    for t in range(6, 0, -1):
        kernel = product(A if t <= 3 else I, A if t <= 4 else I)
        image = {pi(t, g) for g in kernel}
        assert len(image) == {1: 60, 2: 3600, 3: 3600, 4: 60, 5: 1, 6: 1}[t]
        stage = set(product(stages[t], stages[t-1]))
        assert all(mul(a, c) == mul(c, a) and mul(b, d) == mul(d, b)
                   for a, b in stage for c, d in stage)
        assert len({pi(t, n) for n in stage}) == len(stage)
        orbit = {(mul(a, c), mul(b, d)) for a, b in stage for c, d in orbit}
        assert orbit == set(product(suffixes[t], suffixes[t-1]))
        counts.append(len(orbit))
    return list(reversed(counts))


if __name__ == "__main__":
    print("permutations and even permutations", check_routing())
    print("remaining products on the diagonal tests", check_layers())

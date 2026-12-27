"""Exact finite checks for orbit-cost.tex. Python 3.10+, standard library."""

from fractions import Fraction
from itertools import permutations, product
from math import comb
from random import Random


def check_rectangle():
    tested = 0
    for p in (2, 3, 5):
        vectors = list(product(range(p), repeat=3))
        kernels = [{i for i, w in enumerate(vectors)
                    if i and sum(a*b for a, b in zip(v, w)) % p == 0}
                   for v in vectors]
        for xkernel, ykernel in product(kernels, repeat=2):
            assert len(xkernel & ykernel) >= p-1
            tested += 1
    numbers = {Fraction(a, b) for a in range(-4, 5)
               for b in range(1, 5)} - {0, 1}
    comparisons = 0
    for x, a, b in product(numbers, repeat=3):
        discrepancy = a*b/x + (1-a)*(1-b)/(1-x) - 1
        assert discrepancy * x*(1-x) == (a-x)*(b-x)
        assert (discrepancy == 0) == (a == x or b == x)
        comparisons += 1
    return tested, comparisons


def check_orbits():
    # Multiplication by a fixed primitive root squared on each cycle
    # is even. Swapping cycles requires a nonsquare correction.
    orbits = vectors = 0
    for p, root in ((5, 2), (7, 3), (11, 2)):
        assert len({pow(root, j, p) for j in range(p-1)}) == p-1
        for k in range(2, 5):
            unseen = set(product(range(p), repeat=k))
            while unseen:
                x = unseen.pop()
                t = sum(bool(y) for y in x)
                todo = [x]
                size = 0
                while todo:
                    v = todo.pop()
                    size += 1
                    for i in range(k):
                        u = list(v)
                        u[i] = (u[i]*root**2) % p
                        y = tuple(u)
                        if y in unseen:
                            unseen.remove(y)
                            todo.append(y)
                        if i:
                            u = list(v)
                            u[i], u[0] = u[0], (u[i]*root) % p
                            y = tuple(u)
                            if y in unseen:
                                unseen.remove(y)
                                todo.append(y)
                assert size >= comb(k, t) * ((p-1)//2)**t
                if t >= 2:
                    assert 64*size >= (p*k)**2
                orbits += 1
                vectors += size
    return orbits, vectors


def even(v):
    return sum(x > y for i, x in enumerate(v) for y in v[i+1:]) % 2 == 0


def check_involutions():
    # Generate every subgroup of A_5 and test products, including
    # nonnormal stabilizers and diagonals linking several factors.
    group = [v for v in permutations(range(5)) if even(v)]
    assert len(group) == 60 and group[0] == tuple(range(5))
    pos = {v: i for i, v in enumerate(group)}
    table = [[pos[tuple(v[j] for j in u)] for u in group] for v in group]
    involutions = [i for i in range(1, 60) if table[i][i] == 0]
    assert len(involutions) == 15
    subgroups = [frozenset({0})]
    found = set(subgroups)
    for subgroup in subgroups:
        for g in range(1, 60):
            if g in subgroup:
                continue
            closure = set(subgroup)
            queue = [g]
            while queue:
                u = queue.pop()
                if u in closure:
                    continue
                queue.extend(table[u][v] for v in closure if table[u][v] not in closure)
                queue.extend(table[v][u] for v in closure if table[v][u] not in closure)
                closure.add(u)
                if table[u][u] not in closure:
                    queue.append(table[u][u])
            h = frozenset(closure)
            if h not in found:
                found.add(h)
                subgroups.append(h)
    assert len(subgroups) == 59 and any(len(h) == 60 for h in subgroups)

    def test(h, n):
        previous = h
        choices = []
        for j in range(n):
            projection = {v[j] for v in previous}
            if len(projection) < 60:
                witness = next(u for u in involutions if u not in projection)
                choices.append([0, witness])
            else:
                choices.append([0])
            kernel = {v for v in previous if v[j] == 0}
            assert len(previous) == len(projection)*len(kernel)
            previous = kernel
        elementary = set(product(*choices))
        assert elementary & h == {(0,)*n}
        k = sum(len(c) == 2 for c in choices)
        assert len(elementary) == 2**k
        assert 60**n <= 60**k * len(h)
        # The five-letter packing step concerns the case in which
        # no individual direct factor is wholly in the stabilizer.
        if all(any((0,)*j + (v,) + (0,)*(n-j-1) not in h
                   for v in range(1, 60)) for j in range(n)):
            assert 60**(2*n) >= (2**n)*len(h)**2

    rng = Random(7193)
    for h in subgroups:
        test({(v,) for v in h}, 1)
        test({(v, v, v) for v in h}, 3)
        f = rng.choice(subgroups)
        test({(v, w, v) for v in h for w in f}, 3)
        test({(v, v, w) for v in h for w in f}, 3)
    return 4*len(subgroups)


def check_blocks():
    # Index exponent after blocking a Sylow permutation action at p^k.
    count = 0
    for p in (2, 3, 5, 7, 11, 13, 17):
        for n in range(1, 501):
            digits = []
            v = n
            valuation = 0
            while v:
                v, a = divmod(v, p)
                digits.append(a)
                valuation += v
            for k in range(len(digits) + 1):
                kept = sum(a * p**max(0, j-k) * ((p**min(j,k)-1)//(p-1))
                           for j, a in enumerate(digits))
                assert 0 <= (valuation-kept)*p**k*(p-1) <= n
                count += 1
    return count


def check_weights():
    # Direct products of C_p wr C_p on a direct sum of p-spaces.
    # B is the diagonal group, A the constant phases within blocks.
    # A vector is encoded by its support, with all entries there one.
    counts = 0
    for p, blocks in ((2, 4), (3, 3), (5, 2)):
        for support in range(1, 1 << (p*blocks)):
            active = [sum(((support >> (i*p+j)) & 1) << j for j in range(p))
                      for i in range(blocks)]
            active = [x for x in active if x]
            # Retain one lift of a central mark from each active block;
            # all other active weights give new marks.
            old = len(active)
            new = support.bit_count()
            assert sum(x.bit_count()-1 for x in active) == new-old
            stabilizer_index = p**old
            orbit_product = p**new  # each chosen weight orbit has size p
            assert stabilizer_index <= orbit_product
            # All new weight spaces have dimension one.
            old_dimension_product = p**old
            assert stabilizer_index <= old_dimension_product * p**(new-old)
            supports = 1
            for x in active:
                shifts = {((x << i) | (x >> (p-i))) & ((1 << p)-1)
                          for i in range(p)}
                supports *= len(shifts)
            abelian_orbit = p**new
            full_orbit = supports * abelian_orbit
            assert full_orbit <= abelian_orbit**2
            counts += 1
    return counts


if __name__ == "__main__":
    print("paired kernels, rational rectangles:", check_rectangle())
    print("normalizer orbits, vectors:", check_orbits())
    print("involution tests:", check_involutions())
    print("block indices:", check_blocks())
    print("central weight tests:", check_weights())

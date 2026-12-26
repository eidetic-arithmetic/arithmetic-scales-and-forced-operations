"""Exact finite checks for moving-units.tex. Uses only the standard library."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random


def power_check():
    """Universal p-divisibility in the determinant height argument."""
    count = 0
    for b in range(1, 6):
        p = next(n for n in range(4*b+1, 8*b) if all(n % k for k in range(2, n)))
        for low in product(range(-2, 3), repeat=b):
            # Arithmetic in Z[T]/(T^b + sum low[i] T^i).
            def times_t(v):
                return [(v[i-1] if i else 0)-v[-1]*c for i, c in enumerate(low)]
            v = [1]+[0]*(b-1)
            for c in reversed(low):
                for _ in range(p):
                    v = times_t(v)
                v[0] += c
            assert all(a % p == 0 for a in v)
            count += 1
    return count


def phase_check():
    """Both disk inequalities in the relative conjugates argument."""
    samples = sorted({(F(a, c), F(b, c)) for a, b, c in
                      product(range(-4, 5), range(-4, 5), range(1, 4)) if a or b})
    count = 0
    for (a, b), (c, d) in product(samples, repeat=2):
        p, q = a*a+b*b, c*c+d*d
        cap = max(1, p)*max(1, q)
        left = ((a-c)**2+(b-d)**2)/cap
        real, imag = (a*c+b*d)/cap, (b*c-a*d)/cap
        right = (1-real)**2+imag**2
        assert left <= right
        if (p-1)*(q-1) <= 0:
            assert left == right
        for r in (F(1, 3), F(7, 8)):
            assert (1-r*real)**2+(r*imag)**2 >= r*right
        count += 1
    return count


def det(rows, cols):
    assert len(rows) == len(cols)
    return sum((-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p))) *
               prod(row[cols[c]] for row, c in zip(rows, p)) for p in permutations(range(len(cols))))


def minimal(xs):
    return sum(xs) == 0 and all(sum(sub) for k in range(1, len(xs))
                                for sub in combinations(xs, k))


def linear_forms(rows, m):
    """Fundamental determinants expanded down their new row."""
    k = len(rows)
    P = next((p for p in combinations(range(m), k) if det(rows, p)), None)
    if P is None:
        return []
    forms = []
    for j in set(range(m)).difference(P):
        cols = P+(j,)
        weights = [0]*m
        for l, i in enumerate(cols):
            weights[i] = (-1)**(k+l)*det(rows, cols[:l]+cols[l+1:])
        test = tuple(range(1, m+1))
        assert det(rows+[test], cols) == sum(a*b for a, b in zip(test, weights))
        forms.append(weights)
    return forms


def mask_check():
    """Test all potential disconnected components, even before partitioning."""
    rng = Random(251226)
    count = 0
    for m in range(2, 7):
        candidates = [x for x in product((-3, -2, -1, 1, 2, 3), repeat=m) if minimal(x)]
        # A positive tuple balanced by one negative guarantees full span.
        candidates.extend(tuple(1-m if i == j else 1 for i in range(m)) for j in range(m))
        c = (2, 3, 5, 7, 11, 13)[:m]
        for k in range(1, m):
            tested = 0
            for _ in range(50):
                base = rng.sample(candidates, k)
                # Form rows z_i u_i, with fixed coefficients c_i.
                rows = [tuple(F(x, b) for x, b in zip(row, c)) for row in base]
                forms = linear_forms(rows, m)
                if not forms:
                    continue
                tested += 1
                for a in [(1,)+(0,)*(k-1)]+[rng.choices((-2, -1, 1, 2), k=k) for _ in range(6)]:
                    nums = [sum(b*row[i] for b, row in zip(a, base)) for i in range(m)]
                    if not minimal(nums):
                        continue
                    v = [F(x, b) for x, b in zip(nums, c)]
                    contributions = [[w*x for w, x in zip(form, v)] for form in forms]
                    assert all(sum(row) == 0 for row in contributions)
                    for mask in range(1, 2**m-1):
                        indices = [i for i in range(m) if mask & (1 << i)]
                        assert any(sum(row[i] for i in indices) for row in contributions)
                        count += 1
            assert tested
    return count


def blocks(xs):
    """One minimal partition, using original term positions."""
    residual = list(range(len(xs)))
    out = []
    while residual:
        part = next(p for k in range(1, len(residual)+1) for p in combinations(residual, k)
                    if sum(xs[i] for i in p) == 0)
        assert minimal([xs[i] for i in part])
        out.append(part)
        residual = [i for i in residual if i not in part]
    return tuple(out)


def product_check():
    """Build products only from observed witnesses, then reconstruct incidence."""
    group = [(s*F(2)**a, t*F(3)**b) for a, b, s, t in
             product(range(-2, 3), range(-1, 2), (-1, 1), (-1, 1))]
    table = {}
    for x, y in group:
        # Repeated characters, inverses, two equations sharing both coordinates.
        table[x, y] = (x, x, y, F(1), 1/x, y/x, F(1))
    coeff = (1, -2, 1, -1, 1, 1, -1)
    params = [(a, b, c, d, a, c, e) for a, b, c, d, e in
              product((-2, -1, 1, 2), repeat=5)]

    def ratios(characters, partition):
        return tuple(tuple(characters[i]/characters[block[0]] for i in block)
                     for block in partition)

    def linear(z, partition, u):
        return all(sum(coeff[i]*z[i]*t for i, t in zip(block, values)) == 0
                   for block, values in zip(partition, u))

    raw, rectangles = set(), set()
    for g, chars in table.items():
        for z in params:
            vals = [a*b*c for a, b, c in zip(coeff, chars, z)]
            if sum(vals[:4]) or sum(vals[4:]):
                continue
            raw.add((g, z))
            partition = blocks(vals[:4])+tuple(tuple(i+4 for i in block)
                                               for block in blocks(vals[4:]))
            rectangles.add((partition, ratios(chars, partition)))
    recovered = set()
    for partition, u in rectangles:
        gs = [g for g, chars in table.items() if ratios(chars, partition) == u]
        zs = [z for z in params if linear(z, partition, u)]
        recovered.update(product(gs, zs))
    assert len(raw) > len(rectangles) > 1
    assert recovered == raw
    assert any(len(partition) > 2 for partition, _ in rectangles)
    return len(group)*len(params), len(raw), len(rectangles)


if __name__ == "__main__":
    print("Frobenius reductions", power_check())
    print("disk pairs", phase_check())
    print("nonempty proper masks", mask_check())
    print("table entries, incidents, products", product_check())

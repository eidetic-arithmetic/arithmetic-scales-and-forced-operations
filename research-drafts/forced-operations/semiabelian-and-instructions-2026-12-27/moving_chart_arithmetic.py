"""Search for one polynomial decoder beating the minimum monomial order."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, product
from math import gcd, lcm

from instruction_weights import minimum_weights, simplex
from moving_chart_search import fits_one, fits_two, inverses_at, third_rows


def positive_width_two(support, degree):
    """Does a pair of integral weights cover the support? Negative weights allowed."""
    if not support or fits_one(support, degree):
        return True
    allowed = simplex(2, degree)[1:]
    all_pairs = tuple(combinations(support, 2))
    anchor = next((pair for pair in all_pairs
                   if pair[0]*pair[1] < 0 or max(map(abs,pair))//gcd(*pair) > degree), None)
    pairs = (anchor,) if anchor else all_pairs
    inspected = set()
    for x, y in pairs:
        for a, b, c, d, den in inverses_at(degree):
            p, q = x*d-y*b, a*y-c*x
            if p % den or q % den:
                continue
            key = tuple(sorted((p//den, q//den)))
            if key not in inspected:
                inspected.add(key)
                images = {u*key[0]+v*key[1] for u, v in allowed}
                if set(support) <= images:
                    return True
    return False


def monomial_projection(gamma, degree):
    fibers = defaultdict(list)
    for u in simplex(len(gamma), degree)[1:]:
        alpha = sum(a*b for a, b in zip(u, gamma))
        if alpha:
            fibers[alpha].append(u)
    return fibers


def nonparallel(u, gamma):
    return any(u[i]*gamma[j] != u[j]*gamma[i]
               for i, j in combinations(range(len(gamma)), 2))


def fits_integral_three(support, degree):
    if fits_two(support, degree):
        return True
    candidates = tuple(combinations(support, 2))
    anchors = next((pair for pair in candidates
                    if pair[0]*pair[1] < 0 or max(map(abs,pair))//gcd(*pair) > degree), None)
    pairs = (anchors,) if anchors else candidates
    uv = simplex(3, degree)[1:]
    checked = set()
    for aa, bb in pairs:
        remaining = tuple(x for x in support if x not in (aa,bb))
        for flat, full, delta in third_rows(degree):
            images = {u*aa+v*bb for u,v in flat}
            missing = next((s for s in remaining if delta*s not in images), None)
            if missing is None:
                return True
            for a,b,c,determinant in full:
                num = tuple(x*aa+y*bb+z*missing for x,y,z in zip(a,b,c))
                if any(n%determinant for n in num):
                    continue
                weights = tuple(sorted(n//determinant for n in num))
                if weights in checked:
                    continue
                checked.add(weights)
                values = {u*weights[0]+v*weights[1]+w*weights[2] for u,v,w in uv}
                if set(support) <= values:
                    return True
    return False


def admits_integral(support, degree, width):
    if width == 2:
        return positive_width_two(support, degree)
    if width == 3:
        return fits_integral_three(support, degree)
    actual, tuples = minimum_weights(tuple((a,) for a in support), degree)
    return actual < width or any(all(row[0].denominator == 1 for row in beta) for beta in tuples)


def run(args):
    projected = dict()
    tested = 0
    interval = tuple(range(-args.bound, 0)) + tuple(range(1, args.bound + 1))
    weight_trials = []
    if args.separated:
        bounds = tuple(range(-args.bound,args.bound+1))
        vectors = tuple(v for v in product(bounds,repeat=3) if gcd(*v) == 1)
        for x,w in product(vectors,repeat=2):
            if any(a == 0 for a in w) or len(set(w)) != 3 or not nonparallel(x,w):
                continue
            g = tuple(a + args.separated*2*b for a,b in zip(x,w))
            weight_trials.append((g,tuple(args.separated*b for b in w)))
    else:
        weight_trials = ((g,(0,)*args.width) for g in combinations(interval,args.width))
    for gamma0, offset in weight_trials:
        if gcd(*gamma0) != 1 or gamma0[0] + gamma0[-1] < 0:
            continue
        projection = monomial_projection(gamma0, args.degree)
        if max(map(len, projection.values())) < 2:
            continue
        for modulus in range(2, args.modulus + 1):
            fibers = {z // modulus: us for z, us in projection.items() if z % modulus == 0}
            whole = tuple(sorted(fibers))
            if len(whole) < args.width or gcd(*whole) != 1:
                continue
            status = projected.get(whole)
            if status is None:
                status = admits_integral(whole, args.degree, args.width)
                projected[whole] = status
            if status:
                continue
            for seed0 in product(range(-args.seed_bound, args.seed_bound+1), repeat=args.width):
                seed = tuple(a+b for a,b in zip(seed0,offset))
                if not nonparallel(seed, gamma0):
                    continue
                support = []
                for z, us in sorted(fibers.items()):
                    values = {sum(a*b for a, b in zip(seed, u)) for u in us}
                    if z in values or len(values) >= modulus:
                        support.append(z)
                support = tuple(support)
                if len(support) < args.width or gcd(*support) != 1:
                    continue
                status = projected.get(support)
                if status is None:
                    status = admits_integral(support, args.degree, args.width)
                    projected[support] = status
                tested += 1
                if status:
                    continue
                r, tuples = minimum_weights(tuple((a,) for a in support), args.degree)
                if r != args.width:
                    continue
                print(f"degree={args.degree}, gamma={gamma0}/{modulus}, seed powers={seed}, support={support}")
                print(f"candidate widths/orders: {r}, {len(tuples)}, min={min(lcm(*(c[0].denominator for c in tup)) for tup in tuples)}")
                for alpha in support:
                    print(alpha, fibers[alpha])
                return
    print(f"tested {tested} seed vectors with {len(projected)} supports considered")


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--width", type=int, default=2)
    p.add_argument("--degree", type=int, required=True)
    p.add_argument("--bound", type=int, default=12)
    p.add_argument("--modulus", type=int, default=6)
    p.add_argument("--seed-bound", type=int, default=6)
    p.add_argument("--separated", type=int, default=0)
    run(p.parse_args())

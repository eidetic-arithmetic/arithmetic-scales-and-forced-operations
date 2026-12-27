"""Exact replays of finite torus covers and bridge normalization."""

from fractions import Fraction as Q
from math import lcm, prod

from sympy import Poly, Symbol, cancel, expand, simplify, sqrt


def lifts_at(index, twist, degrees, primes):
    if any((index-twist) % degree for degree in degrees):
        return None
    root = tuple(Q(p)**((index-twist)//degree) for p, degree in zip(primes, degrees))
    assert tuple(Q(p)**twist*u**degree for p, u, degree in zip(primes, root, degrees)) == tuple(
        Q(p)**index for p in primes
    )
    return root


def product_covers():
    # Each twist covers one CRT residue in the product square/cube/fifth map.
    degrees = (2, 3, 5)
    primes = (2, 3, 5)
    period = lcm(*degrees)
    assert period == prod(degrees) == 30
    twists = tuple(range(-1, 29))
    for index in range(-45, 95):
        admissible = [t for t in twists if lifts_at(index, t, degrees, primes)]
        assert admissible == [next(t for t in twists if (index-t) % period == 0)]
    reduced = twists[1:]
    assert all(any(lifts_at(j, t, degrees, primes) for t in reduced) for j in range(29))
    assert all(not any(lifts_at(j, t, degrees, primes) for t in reduced)
               for j in (29, 59, 89))
    # Multiplication of the torus variable by E is possible for any twist
    # only if the coordinate valuation exponents are divisible separately.
    assert next(E for E in range(1, 100) if all(E % d == 0 for d in degrees)) == 30

    separated = [(degree, twist)
                 for degree in degrees for twist in range(-5*degree, 5*degree)]
    D = max(degree for degree, _ in separated)
    E = lcm(*range(1, D+1))
    assert len(separated) == 100 and D == 5 and E == 60
    assert lcm(*(degree for degree, _ in separated)) == 30
    print("Dropping one of the 30 product twists misses every index congruent to 29 modulo 30.")
    print("The 100 separate square, cube and fifth-power maps have maximum degree five.")
    print("The degree-only exponent is 60. The simultaneous exact exponent for these powers is 30.")

    # An open model may omit the point at the chosen origin, although
    # the generic lift is defined and covers the whole subsequent tail.
    origin = lifts_at(-1, -1, degrees, primes)
    assert origin is not None and origin[0]**2 == 1
    for n in range(1, 5):
        point = lifts_at(-1+period*n, -1, degrees, primes)
        assert point is not None and point[0]**2 != 1
    print("The translate based at minus one can omit its origin without losing the generic lift.")


def solve_fraction_bridge():
    # The second and third powers in the anchor use a common stride six.
    # A half-speed bridge presents its source in fourth and sixth powers.
    step = (-2, 3)
    u, v, H, h = 5, -5, 12, 6
    a = Q(1, 2)
    beta = (Q(1, 2), Q(1, 3))
    seed = (Q(2), Q(-3))
    assert a*H == h
    length = 41
    origin_shift = -2
    source = u+H*origin_shift
    target = v+int(a*H)*origin_shift
    shifted = tuple(w*Q(p)**int(a*H*origin_shift*b) for w, p, b in zip(seed, step, beta))
    assert (source, target, shifted) == (-19, -17, (Q(1, 32), Q(-1, 27)))

    x, y = Symbol("x"), Symbol("y")
    # X=(x**12,y**12) is a common cover for the fractional characters.
    entrance = (shifted[0]*x**3, shifted[1]*y**2)
    z3 = (entrance[0]**length-1)/(1-entrance[0])
    q = -1-z3**2
    residual = expand((1-entrance[0])*z3-(entrance[0]**length-1))
    assert residual == 0 and q.subs(x, 1) < 0
    numerator = (q*(Q(step[0])**u*(entrance[0]/seed[0])**4 + residual**2),
                 q*Q(step[1])**u*(entrance[1]/seed[1])**6)
    G = tuple(cancel(part/q) for part in numerator)
    F = (Q(step[0])**v*(entrance[0]/seed[0])**2, Q(step[1])**v*(entrance[1]/seed[1])**3)
    assert tuple(simplify(b) for b in G) == (Q(step[0])**source*x**12, Q(step[1])**source*y**12)
    assert tuple(simplify(b) for b in F) == (Q(step[0])**target*x**6, Q(step[1])**target*y**6)
    assert len(Poly(cancel(z3), x).terms()) == length

    # Move target -17 forward to -5. The postcomposition is affine in
    # the actual stored slots (1+entrance[0], -2+entrance[1], z3).
    move = v-target
    assert move == 2*h
    forwarded = tuple(w*Q(p)**int(move*b) for w, p, b in zip(shifted, step, beta))
    assert forwarded == seed
    for n in range(4, 8):
        j = source+H*n
        k = v+int(a*H)*n
        source_unshifted = tuple(w*Q(p)**int(a*H*n*b) for w, p, b in zip(shifted, step, beta))
        assert tuple(Q(p)**u*(b/w)**power for p, b, w, power in zip(step, source_unshifted, seed, (4, 6))) == tuple(
            Q(p)**j for p in step
        )
        target_slots = tuple(b*Q(p)**int(move*w) for b, p, w in zip(source_unshifted, step, beta))
        assert target_slots == tuple(w*Q(p)**int((k-v)*b) for w, p, b in zip(seed, step, beta))
        assert k < j
    print("A genuine half-speed bridge moves source minus 19 and anchor minus 17 to the new anchor origin.")
    print("Its common decoder denominator is negative. The sparse register has 41 reduced numerator terms.")


def stride_product():
    slopes = (Q(1, 3), Q(1, 2))
    strides = (2, 3)
    common = lcm(*strides)
    old_H = 6
    assert tuple(a*old_H for a in slopes) == strides
    assert not any((a*old_H) % common == 0 for a in slopes)
    H = next(j for j in range(old_H, 100, old_H) if all((a*j) % common == 0 for a in slopes))
    assert H == 36
    reserved_modulus = 2*common
    reserved = (11, 5)
    assert all(t % common == common-1 for t in reserved)
    v = -1
    step = (-2, 3)
    seen = set()
    for n in range(2, 8):
        j = H*n
        source = tuple(Q(p)**(j//6) for p in step)
        assert tuple(b**6 for b in source) == tuple(Q(p)**j for p in step)
        for i, (a, h) in enumerate(zip(slopes, strides)):
            target = v+int(a*j)
            assert source == tuple(Q(p)**((target-v)//h) for p in step)
            adjustments = next(q for q in range(2) if (target-q*common) % reserved_modulus == reserved[i])
            seen.add((i, adjustments))
            actual = target-adjustments*common
            endpoint = tuple(b*Q(p)**(-adjustments*(common//h)) for b, p in zip(source, step))
            assert endpoint == tuple(Q(p)**((actual-v)//h) for p in step)
            assert tuple(Q(p)**v*y**h for p, y in zip(step, endpoint)) == tuple(
                Q(p)**actual for p in step
            )
            reserved_step = tuple(y*Q(p)**(-reserved_modulus//h) for p, y in zip(step, endpoint))
            assert reserved_step == tuple(Q(p)**((actual-reserved_modulus-v)//h) for p in step)
            assert actual < j and actual % reserved_modulus == reserved[i]
    assert seen == {(0, 0), (1, 0), (1, 1)}
    print("Stride six works separately but fails under the common anchor stride.")
    print("Stride 36 reaches both reserved progressions modulo 12 via the tested adjustments.")


def norm_one_descent():
    z = Symbol("z")
    two = sqrt(2)
    numerator = z-1
    denominator = two*(z+1)

    def conjugate(expr):
        return expr.subs({z: 1/z, two: -two}, simultaneous=True)

    assert simplify(conjugate(numerator)*denominator-numerator*conjugate(denominator)) == 0
    assert simplify(numerator-conjugate(numerator)) != 0
    assert simplify(denominator-conjugate(denominator)) != 0

    e = 3+2*two
    root = 1+two
    conjugate_root = 1-two
    assert expand(root**2) == e and expand(root*conjugate_root) == -1
    assert expand(e*(3-2*two)) == 1
    for n in range(-3, 4):
        point = simplify(e**n)
        cayley = simplify((point-1)/(two*(point+1)))
        assert cayley.is_Rational
        # The two coordinates of the squared norm-one vector descend.
        a = simplify((point+1/point)/2)
        b = simplify((point-1/point)/(2*two))
        assert a.is_Rational and b.is_Rational and a*a-2*b*b == 1
        assert expand((a*a+2*b*b)+2*a*b*two) == expand(point**2)
    print("The Cayley fraction descends by the cross-product test while neither part is fixed.")
    print("The step is a square over the splitting field, but its two roots have norm minus one.")


def sparse_root():
    z1, z2, x = map(Symbol, ("z1", "z2", "x"))
    N = 47
    leading = (1-z1)**2
    constant = -(z1**N-1)**2*z2**(-2*N)
    f = (z1**N-1)*z2**(-N)/(1-z1)
    g = expand(simplify(leading*f))
    assert expand(g*g+leading*constant) == 0
    assert len(g.as_ordered_terms()) == 4
    reduced_top, reduced_bottom = cancel(f*z2**N).as_numer_denom()
    assert reduced_bottom == 1 and len(Poly(reduced_top, z1).terms()) == N
    specialize = {z1: x, z2: x**2}
    shift = 2*N+1
    shifted_g = Poly(expand(x**shift*g.subs(specialize)), x)
    shifted_c = Poly(expand(x**(2*shift)*(leading*constant).subs(specialize)), x)
    assert all(i > 0 for (i,), _ in shifted_c.terms())
    assert len(shifted_g.terms()) == 4 and (shifted_g*shifted_g+shifted_c).is_zero
    print("A Laurent quadratic root turns monic with four terms after shifting negative exponents.")
    print("Reducing the original fraction first would expose 47 numerator terms.")


if __name__ == "__main__":
    product_covers()
    solve_fraction_bridge()
    stride_product()
    norm_one_descent()
    sparse_root()

"""Exact small replays of sparse depth and switching reset arguments."""

from fractions import Fraction
from math import isqrt, prod

from sympy import Matrix, Rational, diag, eye, hessian, ones, symbols, zeros
from sympy.polys.matrices import DomainMatrix

from check_vector_resets import check_elimination, check_vandermonde, quadratic


def check_sparse_depths():
    primes = (2, 3)

    def record(j):
        exponent = j//2 if j % 2 else j
        return tuple(p**exponent for p in primes) + (j % 2,)

    def decode(row):
        if row[-1]:
            return tuple(p*v*v for p, v in zip(primes, row))
        return row[:2]

    def choose_parent(j):
        if not j % 2:
            return j-2, 2
        half = j//2
        step = half % 2
        return half-step, step

    for j in range(512, 600):
        assert decode(record(j)) == tuple(p**j for p in primes)
        parent = j
        for depth in range(1, 8):
            target, shift = choose_parent(parent)
            row = record(parent)
            image = tuple(Fraction(y, p**shift) for y, p in zip(row, primes)) + (0,)
            assert target < parent and image == record(target)
            parent = target
            expect = j-2*depth if not j % 2 else (j//2)//2*2-2*(depth-1)
            assert parent == expect

    for z in map(Fraction, (2, -2, 3, -3, 5)):
        square = z*z
        observed = z**3+z**(-3)
        assert observed/(square+square**(-2)) == z
    print("A subcritical three-register switch has slopes one and one half for all seven tested depths.")
    print("A primitive pair of powers recovers the signed torus parameter exactly.")


def check_at_equality():
    primes = (2, 3, 5)
    blocks = ((0,), (1, 2))

    def numerator(coordinates):
        inverse_terms = [prod(x for k, x in enumerate(coordinates) if k != i)
                         for i in range(len(primes))]
        q = prod(coordinates)
        return tuple(sum(q*coordinates[i]+inverse_terms[i] for i in block) for block in blocks)

    def point(j):
        return tuple(p**j for p in primes)

    def reading(j):
        return tuple(sum(Fraction(p**j) + Fraction(1, p**j) for p in map(primes.__getitem__, block))
                     for block in blocks)

    def record(j):
        anchor = 2*isqrt(j) if j % 2 else j
        core = point(anchor)
        correction = tuple(prod(core)*x-n for x, n in zip(reading(j), numerator(core)))
        return core, correction

    for j in range(25, 51):
        core, correction = record(j)
        assert tuple((n+v)/prod(core) for n, v in zip(numerator(core), correction)) == reading(j)
        parent = 2*isqrt(j)-2 if j % 2 else j-2
        image = (tuple(Fraction(y, p*p) for y, p in zip(core, primes)), (0,)*len(blocks))
        assert parent < j and image == record(parent)
    # Three different odd starts have the same parent. Farther square
    # blocks have larger parents, while their relative size goes to zero.
    assert len({2*isqrt(j)-2 for j in (101, 103, 105)}) == 1
    assert 0 < Fraction(2*isqrt(10001)-2, 10001) < Fraction(2*isqrt(101)-2, 101)
    print("The equality-width square-root schedule replays exactly and repeats a parent on odd inputs.")


def check_mixing():
    sizes = (12, 26)
    d = sum(sizes)
    r = d+2
    identity = eye(r)
    linear = eye(r)
    linear.row_swap(1, sizes[0]+1)
    linear[2, sizes[0]+2] = 2
    linear[sizes[0]+4, 3] = -1
    linear[d, :] = identity[0, :]
    linear[d+1, :] = zeros(1, r)
    assert DomainMatrix.from_Matrix(linear).rank() == d
    embed = identity[:, :d]
    kernel = Matrix.hstack(*(linear[d:, :]*embed).nullspace())
    inside = embed*kernel
    assert inside.cols == d-1 and linear[d:, :]*inside == zeros(2, d-1)

    quadratics = []
    blocks = (slice(0, sizes[0]), slice(sizes[0], d))
    for block in blocks:
        left = inside[block, :]
        right = linear[block, :]*inside
        n = left.rows
        form = eye(n)+ones(n)
        diagonal = diag(*((-1)**i*(i+1) for i in range(n)))
        quadratics.append(left.T*form*left+right.T*diagonal*form*diagonal*right)

    for ell, block in enumerate(blocks):
        prior = list(range(block.start))
        outside = [i for i in range(d) if i not in range(block.start, block.stop)]
        restrictions = inside[outside, :]
        if prior:
            restrictions = restrictions.col_join(linear[prior, :]*inside)
        subspace = Matrix.hstack(*restrictions.nullspace())
        assert subspace.cols > 4*len(blocks)
        assert all(subspace.T*q*subspace == zeros(subspace.cols) for q in quadratics[:ell])
        assert DomainMatrix.from_Matrix(subspace.T*quadratics[ell]*subspace).rank() == subspace.cols
    def rank_mod_prime(prime, imaginary):
        # The specialization i -> imaginary proves a lower bound on
        # the rank over the Gaussian rationals.
        matrix = (quadratics[0]+imaginary*quadratics[1]).tolist()
        rank = 0
        for column in range(len(matrix)):
            pivot = next((j for j in range(rank, len(matrix)) if matrix[j][column] % prime), None)
            if pivot is None:
                continue
            matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
            inverse = pow(int(matrix[rank][column]) % prime, -1, prime)
            for j in range(rank+1, len(matrix)):
                scale = matrix[j][column]*inverse % prime
                matrix[j][column:] = [(x-scale*y) % prime
                                      for x, y in zip(matrix[j][column:], matrix[rank][column:])]
            rank += 1
        return rank

    rank_bound = max(rank_mod_prime(p, i) for p, i in ((5, 2), (13, 5), (17, 4), (29, 12)))
    assert rank_bound > 2*len(blocks)
    print("A singular affine linear part mixes the blocks. Both real restriction ranks exceed the bound.")
    print(f"The tested complex pencil member has exact rank lower bound {rank_bound}.")


def hessian_formula(kappa, scales, coordinates):
    terms = [c*u**kappa for c, u in zip(scales, coordinates)]
    total = sum(terms)
    derivative = Matrix([kappa*t/u for t, u in zip(terms, coordinates)])
    diagonal = [2*kappa*t/u**2*((2*kappa-1)*t+(kappa-1)*total)
                for t, u in zip(terms, coordinates)]
    return 2*derivative*derivative.T+diag(*diagonal)


def check_hessian():
    kappa = Rational(3, 2)
    u = symbols("u:3", positive=True)
    scales = (1, -2, 3)
    values = (1, 4, 9)
    symbolic = quadratic(tuple(c*x**kappa for c, x in zip(scales, u)))
    assert hessian(symbolic, u).subs(dict(zip(u, values))) == hessian_formula(kappa, scales, values)

    # The reduced active space has one proportional pair. One further
    # chart coordinate is identically zero, so it was removed first.
    active = 13
    values = (1, 1) + tuple(i*i for i in range(2, active))
    scales = (1, 1) + tuple((-1)**i for i in range(2, active))
    form = hessian_formula(kappa, scales, values)
    coordinate_pair = Matrix([[1, -1]+[0]*(active-2)])
    space = Matrix.hstack(*coordinate_pair.nullspace())
    assert DomainMatrix.from_Matrix(space.T*form*space).rank() >= (active+1)-4*2-2 > 0
    print("The fractional-power Hessian agrees with direct differentiation and stays nonzero on a cut.")


if __name__ == "__main__":
    check_sparse_depths()
    check_at_equality()
    check_vandermonde()
    check_elimination()
    check_mixing()
    check_hessian()

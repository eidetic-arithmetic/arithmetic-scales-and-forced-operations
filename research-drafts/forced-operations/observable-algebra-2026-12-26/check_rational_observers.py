"""Exact word, degree, and good-prime checks for rational-observers.tex."""

from itertools import product

import sympy as sp


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def read(expression, variables, images):
    return sp.cancel(expression.xreplace(dict(zip(variables, images))))


def rational_rank(expressions, variables):
    fractions = [sp.fraction(sp.cancel(f)) for f in expressions]
    common = sp.Integer(1)
    for _, denominator in fractions:
        common = sp.lcm(common, denominator)
    rows = [sp.Poly(sp.cancel(common * p / q), *variables, domain=sp.QQ).as_dict() for p, q in fractions]
    monomials = sorted(set().union(*rows))
    return sp.Matrix([[row.get(monomial, 0) for monomial in monomials] for row in rows]).rank()


def word_growth(variables, readings, generators, limit):
    basis = []
    candidates = readings
    dimensions = []
    while True:
        old_size = len(basis)
        for candidate in candidates:
            if rational_rank([*basis, candidate], variables) > len(basis):
                basis.append(candidate)
        dimensions.append(len(basis))
        if len(basis) == old_size or len(basis) > limit:
            return dimensions, basis
        candidates = [read(f, variables, image) for f in basis for image in generators]


def reduce_matrix(matrix, prime):
    return sp.ImmutableMatrix(matrix.applyfunc(lambda x: int(x) % prime))


def finite_matrix_image(generators, prime):
    identity = sp.ImmutableMatrix(sp.eye(generators[0].rows))
    seen = {identity}
    queue = [identity]
    for matrix in queue:
        for generator in generators:
            member = reduce_matrix(generator * matrix, prime)
            if member not in seen:
                queue.append(member)
                seen.add(member)
    return seen


def homogenize(expression, variables, extra, degree):
    return sp.expand(sum(c * extra**(degree - sum(monomial)) * sp.prod(x**e for x, e in zip(variables, monomial))
                         for monomial, c in sp.Poly(expression, *variables).terms()))


def check_infinite_linear_span():
    x, y = sp.symbols("x y")
    f = 1 / x**2
    g = 1 / (x + 1)**2
    require(sp.cancel((1 / g - 1 / f - 1) / 2 - x) == 0, "two readings recover the parameter rationally")
    require(sp.fraction(f)[1] != sp.fraction(g)[1], "the two readings have distinct poles")
    word_vectors = [sp.expand((y + n)**2 - (x + n)**2) for n in range(-6, 7)]
    initial, successor = word_vectors[6:8]
    for n, vector in zip(range(-6, 7), word_vectors):
        require(sp.expand(vector - ((1 - n) * initial + n * successor)) == 0,
                "diagonal vectors lie in the two-word basis")
    require(rational_rank([initial, successor], (x, y)) == 2, "the two word vectors are independent")
    diagonal, _ = word_growth((x, y), [initial], ((x + 1, y + 1), (x - 1, y - 1)), limit=4)
    require(diagonal == [1, 2, 2], "diagonal growth stabilizes at two")
    translation = sp.ImmutableMatrix([[1, 1], [0, 1]])
    h = len(finite_matrix_image([translation], 3))
    require(h == 3, "translation has index three at the good prime")
    limit = h * 2 + 1
    dimensions, basis = word_growth((x,), [sp.Integer(1), f], ((x + 1,), (x - 1,)), limit)
    require(dimensions == [2, 4, 6, 8] and len(basis) > limit, "linear growth exceeds the good-prime bound")
    u = 1 / x
    forward = read(u, (x,), (x + 1,))
    backward = read(u, (x,), (x - 1,))
    require(sp.cancel(forward - u / (1 + u)) == 0 and sp.cancel(backward - u / (1 - u)) == 0,
            "rational updates and their inverses use one reading")
    print(f"Translation: diagonal dimensions {diagonal}; linear dimensions {dimensions} exceed the bound {limit}.")
    print("Two word readings recover x, and the single reading 1/x has explicit inverse rational updates.")


def check_finite_orbit():
    x, z = sp.symbols("x z")
    reflection = sp.ImmutableMatrix([[-1, 0], [0, 1]])
    h = len(finite_matrix_image([reflection], 3))
    require(h == 2, "reflection has index two at the good prime")
    dimensions, basis = word_growth((x,), [sp.Integer(1), 1 / (x - 1)], ((-x,),), limit=h + 1)
    require(dimensions == [2, 3, 3], "finite pole union yields exactly one added register")
    require(rational_rank([1 / (x - 1), 1 / (x + 1), *basis], (x,)) == len(basis), "both poles are read")
    common = (x - z) * (-x - z)
    cleared = [sp.cancel(common * f) for f in (sp.Integer(1), 1 / (x - z), -1 / (x + z))]
    require(all(sp.fraction(value)[1] == 1 for value in cleared), "the product of homogenized denominators works")
    denominator = homogenize(x - 1, (x,), z, 2)
    numerator = homogenize(x**2, (x,), z, 2)
    require(denominator == z * x - z**2 and numerator == x**2, "homogenization records the pole at infinity")
    require(denominator.subs({x: 1, z: 0}) == 0 and numerator.subs({x: 1, z: 0}) != 0,
            "the affine denominator alone would miss the pole at infinity")
    print(f"Reflection at 3: index {h}, word dimensions {dimensions}, and exactly one extra affine register.")
    print("Degree-two homogenization includes the pole at infinity of x^2/(x-1).")


def check_infinite_group_with_finite_span():
    x, y, z = sp.symbols("x y z")
    first = sp.ImmutableMatrix([[-1, 0, 0], [0, 1, 1], [0, 0, 1]])
    second = sp.ImmutableMatrix([[1, 0, 0], [1, 1, 0], [0, 0, 1]])
    image = finite_matrix_image([first, second], 3)
    expected = {sp.ImmutableMatrix([[s, 0, 0], [a, 1, b], [0, 0, 1]])
                for s, a, b in product((1, 2), range(3), range(3))}
    require(image == expected, "plane reductions give all 18 possible matrices")
    require(first * second != second * first, "the comparison generators do not commute")
    h = len(image)
    limit = h**2 + 2
    generators = ((-x, y + 1), (-x, y - 1), (x, y + x), (x, y - x))
    dimensions, basis = word_growth((x, y), [sp.Integer(1), y / (x - 1)], generators, limit)
    expected_readings = [sp.Integer(1), y / (x - 1), y / (x + 1), 1 / (x - 1), 1 / (x + 1)]
    require(dimensions == [2, 5, 5], "plane word growth stabilizes after one step")
    require(rational_rank([*basis, *expected_readings], (x, y)) == 5, "the claimed simple-pole basis spans")
    homogeneous = [sp.Integer(1), y / (x - z), y / (x + z), z / (x - z), z / (x + z)]
    common = (x - z) * (x + z)
    common_from_reduction = (x - z)**9 * (x + z)**9
    require(sp.Poly(common_from_reduction, x, y, z).total_degree() == h, "degree of the product of coset denominators")
    for reading in homogeneous:
        p, q = sp.fraction(sp.cancel(common * reading))
        require(q == 1 and sp.Poly(p, x, y, z).total_degree() == 2,
                "all five readings embed into homogeneous degree-two sections")
    print(f"Noncommuting plane comparisons: index {h}, bound {limit}, dimensions {dimensions}, three extra registers.")


def valuation(integer, prime):
    exponent = 0
    while integer % prime == 0:
        integer //= prime
        exponent += 1
    return exponent


def check_good_prime_hypotheses():
    count = 0
    for prime, unit, n in product((3, 5, 7), (1, 2, 8), (2, 3, 4, 5, 7)):
        if unit % prime and n % prime:
            value = 1 + prime * unit
            require(valuation(value**n - 1, prime) == 1, "prime-to-p powering leaves the valuation")
            require(valuation(value**prime - 1, prime) == 2, "p-powering raises the valuation")
            count += 2
    bases = (4, 7, 10)
    columns = tuple(product(bases, range(3)))
    matrix = sp.Matrix([[j**degree * base**j for base, degree in columns] for j in range(len(columns))])
    require(matrix.rank() == len(columns), "three exponential bases with degree-two coefficients are independent")
    reflection = sp.ImmutableMatrix([[-1, 0], [0, 1]])
    require(len(finite_matrix_image([reflection], 2)) == 1, "the bad prime 2 misses the reflection")
    omega = (-1 + sp.sqrt(3) * sp.I) / 2
    orbit = {sp.expand(omega**j) for j in range(3)}
    require(len(orbit) == 3 and sp.expand(omega**3) == 1, "three distinct poles form a cubic root-of-unity orbit")
    u = sp.symbols("u")
    cyclotomic = sp.Poly(u**2 + u + 1, u, domain=sp.ZZ)
    require(cyclotomic.eval(1) == 3, "the norm of 1 - omega is 3")
    require(sp.Poly(cyclotomic.as_expr(), u, modulus=3) == sp.Poly((u - 1)**2, u, modulus=3),
            "the cyclotomic relation at the ramified prime forces omega = 1")
    print(f"Good primes: {count} exact valuation checks and a rank-{matrix.rank()} exponential-polynomial matrix.")
    print("Bad primes: reflection reduces to 1 at 2, and a primitive cube root reduces to 1 at its ramified prime.")


def main():
    check_infinite_linear_span()
    check_finite_orbit()
    check_infinite_group_with_finite_span()
    check_good_prime_hypotheses()
    print("All rational observer regressions passed.")


if __name__ == "__main__":
    main()

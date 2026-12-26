"""Exact regressions for observable-core.tex. Run with Python and SymPy."""

import sympy as sp


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def substitute(expression, variables, images):
    return sp.expand(expression.xreplace(dict(zip(variables, images))))


def polynomial_rank(expressions, variables):
    coefficients = [sp.Poly(f, *variables, domain=sp.QQ).as_dict() for f in expressions]
    monomials = sorted(set().union(*coefficients))
    return sp.Matrix([[row.get(monomial, 0) for monomial in monomials] for row in coefficients]).rank()


def word_dimensions(variables, readings, generators):
    basis = []
    candidates = [sp.Integer(1), *readings]
    dimensions = []
    while True:
        for candidate in candidates:
            if polynomial_rank([*basis, candidate], variables) > len(basis):
                basis.append(candidate)
        dimensions.append(len(basis))
        if len(dimensions) > 1 and dimensions[-1] == dimensions[-2]:
            return dimensions
        candidates = [substitute(f, variables, g) for f in basis for g in generators]


def observation_basis(variables, readings, domain=sp.QQ):
    observed = sp.symbols(f"u0:{len(readings)}")
    equations = [u - f for u, f in zip(observed, readings)]
    return observed, sp.groebner(equations, *variables, *observed, order="lex", domain=domain)


def membership(expression, observed, basis):
    remainder = basis.reduce(sp.expand(expression))[1]
    return remainder.free_symbols <= set(observed)


def double_fibre(variables, readings):
    other = tuple(sp.Dummy(f"{v}_other") for v in variables)
    equations = [f - substitute(f, variables, other) for f in readings]
    return other, equations


def vanishes_on_reduced_fibre(expression, equations, variables, domain=sp.QQ):
    inverse = sp.Dummy("inverse")
    basis = sp.groebner([*equations, inverse * expression - 1], inverse, *variables, domain=domain)
    return basis.contains(sp.Integer(1))


def generic_polynomial(variables, readings, numerator, denominator=1, domain=sp.QQ):
    """Compute the graph relation when the observed coordinates are independent."""
    observed, _ = observation_basis(variables, readings, domain)
    inverse, output = sp.symbols("inverse output")
    equations = [u - f for u, f in zip(observed, readings)]
    equations.extend([inverse * denominator - 1, output * denominator - numerator])
    hidden = (*variables, inverse)
    basis = sp.groebner(equations, *hidden, *observed, output, order="lex", domain=domain)
    retained = [f for f in basis if f.free_symbols.isdisjoint(hidden)]
    require(
        all(output in f.free_symbols for f in retained),
        "generic_polynomial requires independent observations",
    )
    generic_basis = sp.groebner(retained, output, domain=domain.frac_field(*observed))
    require(len(generic_basis.polys) == 1, "expected a finite generic relation")
    return output, observed, generic_basis.polys[0].as_expr()


def check_word_growth():
    x, z, h = sp.symbols("x z h")
    variables = (x, z, h)
    readings = (x, z + x**3)
    forward = (2 * x, z, h + x)
    backward = (x / 2, z, h - x / 2)
    for left, right in ((forward, backward), (backward, forward)):
        require(tuple(substitute(f, variables, right) for f in left) == variables, "hidden inverses")
    dimensions = word_dimensions(variables, readings, (forward, backward))
    require(dimensions == [3, 4, 4], "nonlinear observable word span")
    observed, basis = observation_basis(variables, readings)
    u, v = observed
    for hidden_map, expected in ((forward, (2 * u, v + 7 * u**3)),
                                 (backward, (u / 2, v - 7 * u**3 / 8))):
        for reading, formula in zip(readings, expected):
            require(basis.reduce(substitute(reading, variables, hidden_map) - formula)[1] == 0,
                    "descended coordinate formula")
    require(substitute(v - 7 * u**3 / 8, observed, (2 * u, v + 7 * u**3)) == v,
            "observed inverse formula")
    require(not membership(h, observed, basis), "hidden coordinate remains unread")
    require(polynomial_rank([sp.Integer(1), *readings, x**3], variables) == 4,
            "one essential extra affine reading")
    print(f"Nonlinear polynomial comparison: word dimensions {dimensions}; both inverses verified.")

    variables = sp.symbols("x1:5")
    generators = []
    for i in range(len(variables) - 1):
        image = list(variables)
        image[i], image[i + 1] = image[i + 1], image[i]
        generators.append(tuple(image))
    dimensions = word_dimensions(variables, (variables[0],), generators)
    require(dimensions == [2, 3, 4, 5, 5], "mixed adjacent-transposition words")
    separate = [substitute(variables[0], variables, g) for g in generators]
    require(polynomial_rank([sp.Integer(1), variables[0], *separate], variables) == 3,
            "single-letter readouts miss later coordinates")
    print(f"Mixed words: dimensions {dimensions}; individual generators miss two coordinates.")


def check_field_core():
    x, z, h = sp.symbols("x z h")
    variables = (x, z, h)
    readings = (x**2, z)
    forward = (x + 1, z + 1, h)
    backward = (x - 1, z - 1, h)
    dimensions = word_dimensions(variables, readings, (forward, backward))
    require(dimensions == [3, 4, 4], "translation word span")
    observed, basis = observation_basis(variables, readings)
    require(not membership((x + 1)**2, observed, basis), "squared translation fails polynomial descent")
    require(membership(z + 1, observed, basis), "retained coordinate moves polynomially")
    require(sp.expand(((x + 1)**2 - x**2 - 1) / 2) == x, "recovered first coordinate")
    observed_output = (x + 1)**2
    require((observed_output.subs(x, 1), observed_output.subs(x, -1)) == (4, 0),
            "equal old readings yield unequal comparisons")
    output, (u, _), minimum = generic_polynomial(variables, readings, observed_output)
    require(sp.expand(minimum - (output - u - 1)**2 + 4 * u) == 0,
            "off-diagonal sign produces a quadratic generic relation")
    output, (_, v), minimum = generic_polynomial(variables, readings, z + 1)
    require(minimum == output - v - 1, "retained coordinate has linear generic relation")
    print("Translation of a square: unequal outputs 4 and 0; generic degrees 2 and 1.")


def check_fibre_failures():
    s, t, z = variables = sp.symbols("s t z")
    readings = (s, t**2, t**3, z**2)
    observed, graph = observation_basis(variables, readings)
    require(not membership(t, observed, graph), "cusp output has no polynomial representative")
    other, equations = double_fibre(variables, readings)
    _, t_other, _ = other
    pair_basis = sp.groebner(equations, *variables, *other, domain=sp.QQ)
    require(not pair_basis.contains(t - t_other), "nonreduced cusp double fibre sees first jet")
    require(vanishes_on_reduced_fibre(t - t_other, equations, (*variables, *other)),
            "reduced cusp fibres miss first jet")
    require(pair_basis.contains((t - t_other)**3), "cusp fibre difference is nilpotent")
    square, cube = observed[1:3]
    require(graph.contains(t * square - cube) and not graph.contains(square),
            "generic ratio reconstructs cusp parameter")
    print("Cusp comparison: ordinary fibres and the generic field agree; the scheme test fails.")

    readings = (s**3, s**5, t**3, t**5, s**7, z**2)
    swapped = tuple(substitute(f, variables, (t, s, z)) for f in readings)
    dimensions = word_dimensions(variables, readings, ((t, s, z),))
    require(dimensions == [7, 8, 8], "one necessary added seventh power")
    observed, graph = observation_basis(variables, readings)
    require(membership(s**7, observed, graph) and not membership(t**7, observed, graph),
            "one seventh power is missing")
    _, swapped_graph = observation_basis(variables, swapped)
    other, equations = double_fibre(variables, readings)
    pair_basis = sp.groebner(equations, *variables, *other, domain=sp.QQ)
    for f in swapped:
        require(pair_basis.contains(f - substitute(f, variables, other)),
                "swap preserves the scheme double fibre")
    _, u, _ = other
    certificate = (t**2 + u**2) * (t**5 - u**5) - t**2 * u**2 * (t**3 - u**3)
    require(sp.expand(certificate - t**7 + u**7) == 0, "seventh-power certificate")
    require(not pair_basis.contains(t - u), "first power differs on the scheme double fibre")
    require(graph.contains(s * observed[1] - observed[0]**2), "generic s recovery")
    require(graph.contains(t * observed[3] - observed[2]**2), "generic t recovery")
    semigroup = {3 * i + 5 * j for i in range(5) for j in range(3)}
    checks = 0
    for i in range(13):
        for j in range(13):
            for k in range(4):
                monomial = s**i * t**j * z**k
                both = membership(monomial, observed, graph) and membership(monomial, observed, swapped_graph)
                require(both == (i in semigroup and j in semigroup and k % 2 == 0),
                        "intersection of the two old monomial algebras")
                checks += 1
    print(f"Seventh powers: scheme descent passes, polynomial descent fails; {checks} old-core monomials checked.")

    node_readings = (t**2 - 1, t * (t**2 - 1))
    observed, graph = observation_basis((t,), node_readings)
    require(graph.contains(t * observed[0] - observed[1]) and not graph.contains(observed[0]),
            "the node parameter is visible in the generic field")
    require(tuple(f.subs(t, 1) for f in node_readings) == tuple(f.subs(t, -1) for f in node_readings),
            "the exceptional node fibre identifies the two parameters")
    first_output = (t + 1)**2 - 1
    require((first_output.subs(t, 1), first_output.subs(t, -1)) == (3, -1),
            "the exceptional fibre obstructs geometric descent")
    print("Nodal comparison: generic recovery succeeds, but the exceptional fibre gives outputs 3 and -1.")


def check_inseparability():
    s, t, z = variables = sp.symbols("s t z")
    characteristic = 3
    domain = sp.GF(characteristic)
    readings = (s**characteristic, t)
    other, equations = double_fibre(variables, readings)
    s_other, _, _ = other
    pair_basis = sp.groebner(equations, *variables, *other, domain=domain)
    require(not pair_basis.contains((s - s_other)**(characteristic - 1)),
            "inseparable fibre difference has full nilpotence order")
    require(pair_basis.contains((s - s_other)**characteristic), "inseparable fibre difference is nilpotent")
    output, (u, _), minimum = generic_polynomial(variables, readings, s, domain=domain)
    require(minimum == output**characteristic - u, "inseparable generic recovery has degree three")
    print("Characteristic 3: reduced agreement misses a nonzero generic difference of nilpotence order 3.")


def check_unbounded_core():
    t, z, h = variables = sp.symbols("t z h")
    readings = (t**2, t**3, z)
    observed, graph = observation_basis(variables, readings)
    require(graph.contains(t * observed[0] - observed[1]), "the stable field contains t")
    require(membership(z + 1, observed, graph), "the stable algebra retains the translation of z")
    require(not membership(t, observed, graph), "the stable algebra does not contain t")
    short_words = 0
    for bound in range(6):
        derivative = sp.prod(t - n for n in range(-bound, bound + 1))
        candidate = sp.integrate(derivative, t)
        for n in range(-bound, bound + 1):
            pullback = substitute(candidate, variables, (t + n, z + n, h))
            require(membership(pullback, observed, graph), "candidate passes the bounded word test")
            short_words += 1
        n = bound + 1
        pullback = substitute(candidate, variables, (t + n, z + n, h))
        require(not membership(pullback, observed, graph), "the next word rejects the candidate")
    print(f"Translated cusp: {short_words} bounded word checks pass; the next word rejects each candidate.")


def check_overlaps():
    u, v = sp.symbols("u v")
    left, right = u + 1, 2 * u - 1
    require(left.subs(u, 2) == right.subs(u, 2), "agreement at the sampled shared reading")
    require(left.subs(u, 3) != right.subs(u, 3), "one shared reading cannot certify gluing")
    require(sp.expand(u * (u**2 - 1) - (u - 1) * (u**2 + u)) == 0,
            "two regular formulas glue after clearing overlap denominators")
    tangent_intersection = sp.groebner([v, v - u**2], v, u, domain=sp.QQ)
    require(not tangent_intersection.contains(u) and tangent_intersection.contains(u**2),
            "tangent branches agree at a point but fail scheme gluing")
    for equations in ([u, v], [u, v - u], [v, v - u]):
        require(sp.groebner(equations, v, u, domain=sp.QQ).contains(u),
                "each scheme intersection is a reduced origin")
    axis_union_meets_diagonal = sp.groebner([u * v, v - u], v, u, domain=sp.QQ)
    require(not axis_union_meets_diagonal.contains(u), "three pairwise-compatible patches cannot glue")
    print("Overlaps: sampled agreement, tangent branches, and three pairwise-compatible patches.")


def main():
    check_word_growth()
    check_field_core()
    check_fibre_failures()
    check_unbounded_core()
    check_inseparability()
    check_overlaps()
    print("All observable comparison regressions passed.")


if __name__ == "__main__":
    main()

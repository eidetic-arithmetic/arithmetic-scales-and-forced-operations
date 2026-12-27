"""Exact cubic chart identity and a width-five exclusion by integer lines."""

from functools import cache
from itertools import product
from math import gcd, prod

from sympy import Poly, groebner, symbols

from instruction_weights import monomial_fibers, simplex


WEIGHTS = ((1, 0, 0, 0), (0, 2, 0, 0), (0, 1, 0, 0),
           (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 0, 2))

# A row is the exponent and the nonzero coefficient list for its decoder.
DECODER = {
    (0, 0, 0, 1): ((1, (0, 0, 0, 1, 0, 0)),),
    (0, 0, 1, 2): ((1, (0, 0, 0, 0, 1, 1)), (1, (0, 0, 0, 2, 1, 0))),
    (0, 2, 0, 1): ((1, (0, 0, 2, 1, 0, 0)),),
    (0, 2, 0, 2): ((1, (0, 1, 0, 2, 0, 0)), (-1, (0, 0, 2, 0, 0, 1))),
    (0, 2, 1, 0): ((1, (0, 1, 0, 0, 1, 0)),),
    (0, 2, 1, 1): ((1, (0, 1, 0, 1, 1, 0)),),
    (0, 3, 1, 0): ((1, (0, 1, 1, 0, 1, 0)),),
    (1, 0, 0, 3): ((1, (1, 0, 0, 1, 0, 1)),),
    (1, 2, 0, 0): ((1, (1, 1, 0, 0, 0, 0)), (-1, (1, 0, 2, 0, 0, 0))),
}

ROWS = simplex(5, 3)[1:]


def linear(*terms):
    coefficients, rows = zip(*terms)
    return tuple(sum(a*b for a, b in zip(coefficients, column)) for column in zip(*rows))


def tied(row, previous):
    return all(not all(a[i] == a[i+1] for a in previous) or row[i] <= row[i+1]
               for i in range(len(row)-1))


def line(row):
    d = gcd(*row)
    if not d:
        return ()
    if next(x for x in row if x) < 0:
        d = -d
    return tuple(x // d for x in row)


@cache
def lines_at(numerator, denominator=1):
    """None denotes an exact row, so an arbitrary kernel line suffices."""
    choices = {line(linear((denominator, row), (-1, numerator))) for row in ROWS}
    return None if () in choices else frozenset(choices)


def independent(rows):
    """Exact elimination by integer row combinations."""
    basis = {}
    for row in rows:
        for column, pivot in sorted(basis.items()):
            if row[column]:
                row = linear((pivot[column], row), (-row[column], pivot))
                row = line(row) or row
        column = next((i for i, x in enumerate(row) if x), None)
        if column is None:
            return False
        basis[column] = line(row)
    return True


def width_five():
    """Decide the width-five test by enumerating just three anchor rows first."""
    anchors = planar_choices = extensions = 0
    for u in ROWS:
        if not tied(u, ()):
            continue
        for v, p in product(ROWS, repeat=2):
            initial = (u, v, p)
            if not tied(v, (u,)) or not tied(p, (u, v)) or not independent(initial):
                continue
            anchors += 1
            base_sets = (
                lines_at(linear((1, p), (1, u))),
                lines_at(linear((1, p), (1, v), (-3, u))),
                lines_at(linear((1, p), (1, v), (-2, u))),
                lines_at(linear((3, p), (2, v), (-7, u)), 2),
            )
            restricted = [s for s in base_sets if s is not None]
            assert restricted  # The all-exact case would give p=u.
            planar = set(restricted[0]).intersection(*restricted[1:])
            planar = {h for h in planar if independent(initial + (h,))}
            planar_choices += len(planar)
            if not planar:
                continue
            for q in ROWS:
                if not tied(q, initial) or not independent(initial + (q,)):
                    continue
                extensions += 1
                remaining = lines_at(linear((1, q), (1, p), (-4, u)))
                acceptable = planar if remaining is None else planar & remaining
                if any(independent(initial + (q, h)) for h in acceptable):
                    return True, (anchors, planar_choices, extensions)
    return False, (anchors, planar_choices, extensions)


def check_chart():
    t = symbols("t")
    # A function is stored as its powers of t and 1-t.
    valuation = ((-1, 1), (0, -1), (0, 0), (0, 0), (0, 1), (1, -1))
    fibers = monomial_fibers(WEIGHTS, 3)
    for alpha, terms in DECODER.items():
        powered = [(coefficient, linear(*zip(row, valuation))) for coefficient, row in terms]
        assert all(row in fibers[alpha] for _, row in terms)
        a = max(0, *(-p for _, (p, _) in powered))
        b = max(0, *(-q for _, (_, q) in powered))
        numerator = sum(coefficient*t**(p+a)*(1-t)**(q+b) for coefficient, (p, q) in powered)
        assert Poly(numerator-t**a*(1-t)**b, t).is_zero
    print("All nine cubic coefficient identities hold over Q(t).")

    y = symbols("y1:7")
    equations = [sum(c*prod(z**u for z, u in zip(y, row)) for c, row in terms)-1
                 for terms in DECODER.values()]
    y1, y2, y3, y4, y5, y6 = y
    curve = (y4-1, y2*y5-1, y3-1, y1*y6-1, y5*(y6+1)-1)
    assert groebner(equations, *y) == groebner(curve, *y)
    print("The nine equations define exactly the punctured line.")

    def project(alpha):
        return (sum(a * 10000**i for i, a in enumerate(alpha)),)

    rank_one = monomial_fibers(tuple(map(project, WEIGHTS)), 3)
    assert len(rank_one) == len(fibers)
    assert rank_one == {project(alpha): rows for alpha, rows in fibers.items()}
    assert gcd(*(project(alpha)[0] for alpha in DECODER)) == 1
    print("Projection to rank one preserves every degree-three collision.")


if __name__ == "__main__":
    check_chart()
    smaller = ((1, -3, -1, 3), (0, 3, 1, 0), (0, 2, 0, 0),
               (0, 0, 1, 0), (0, 0, 0, 1))
    neighboring = monomial_fibers(smaller, 3)
    assert set(DECODER) - set(neighboring) == {(1, 2, 0, 0)}
    print("Five weights cover the other eight exponents when A+2B is removed.")
    verdict, counts = width_five()
    assert not verdict
    print(f"The exact replay checks {counts[0]} anchor triples and {counts[1]} planar kernel lines.")
    print(f"All {counts[2]} fourth-anchor extensions fail. The geometric minimum is six.")

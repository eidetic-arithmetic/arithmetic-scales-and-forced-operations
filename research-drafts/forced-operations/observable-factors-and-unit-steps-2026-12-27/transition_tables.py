"""Exact finite sampling tests for Observable Factors, section 5.

The data can be points or concatenated input and output rows.  The degree
and dimension certificates require the hypotheses in that section.
"""
from itertools import combinations_with_replacement
from math import prod

import sympy as sp


def monomials(coordinates, degree):
    """All monomials up to a given total degree, beginning with 1."""
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("degree must be a nonnegative integer")
    values = tuple(coordinates)
    return tuple(prod(m, start=sp.S.One)
                 for d in range(degree + 1)
                 for m in combinations_with_replacement(values, d))


def _rows(rows, width):
    result = []
    for row in rows:
        if len(row) != width:
            raise ValueError("wrong row width")
        point = tuple(sp.sympify(v) for v in row)
        if any(v.is_Rational is not True for v in point):
            raise ValueError("exact rational samples required")
        result.append(point)
    if not result:
        raise ValueError("empty table")
    return tuple(result)


def vanishing_equations(rows, coordinates, degree):
    """Basis of the rational polynomials of degree <= degree vanishing on rows."""
    variables = tuple(coordinates)
    if any(not isinstance(x, sp.Symbol) for x in variables) or len(set(variables)) != len(variables):
        raise ValueError("use distinct symbolic coordinates")
    basis = sp.Matrix(monomials(variables, degree))
    data = _rows(rows, len(variables))
    table = sp.Matrix([monomials(point, degree) for point in data])
    return tuple(basis.dot(vector) for vector in table.nullspace())


def determines_parametrization(rows, coordinates, formulas, degree):
    """Test if all table equations through degree hold on a rational image.

    Formula parameters are freely varying.  As in Theorem 5.1 it is separately
    assumed that each observed row belongs to that image closure.
    """
    variables = tuple(coordinates)
    if len(formulas) != len(variables):
        raise ValueError("wrong number of formulas")
    substitution = dict(zip(variables, map(sp.sympify, formulas)))
    return all(sp.cancel(eq.xreplace(substitution)) == 0 for eq in
               vanishing_equations(rows, variables, degree))


def sampling_dimension(equations, coordinates):
    """Dimension of the algebraic zero set by its leading monomial ideal.

    Try all coordinate subsets, practical only in small dimensions.
    Return -1 for the empty variety.
    """
    from itertools import combinations
    variables = tuple(coordinates)
    if not variables:
        return -1 if any(sp.cancel(eq) != 0 for eq in equations) else 0
    basis = sp.groebner(tuple(equations), *variables, order="grevlex", domain=sp.QQ)
    supports = [set(i for i, exponent in enumerate(p.LM(order=basis.order).exponents)
                    if exponent) for p in basis.polys]
    for size in reversed(range(len(variables) + 1)):
        for indices in combinations(range(len(variables)), size):
            if not any(s.issubset(indices) for s in supports):
                return size
    return -1

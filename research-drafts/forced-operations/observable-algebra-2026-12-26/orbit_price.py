"""Exact finite character-price test for Laurent tuples.

Sparse input maps an integer exponent tuple to a coefficient. The search
uses the rational span of the support differences of the primitive tuple,
so exponents may be supplied in an ambient lattice. The coefficient field
is QQ by default and can be a SymPy algebraic field. Galois generators act
on exponent columns and must preserve this span.
The input is taken to be a reading defined over the specified ground
field; no action on the coefficient field is needed to run the test.

A PriceWitness supplies rational characters and a decoder. Its
coefficient dictionaries are indexed by ordinary register monomials,
whose exponent tuples have as many entries as there are characters.
"""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

import sympy as sp
from sympy.polys.matrices import DomainMatrix


@dataclass(frozen=True)
class PriceWitness:
    characters: tuple
    denominator: dict
    numerators: tuple

    @property
    def dimension(self):
        return len(self.characters)


@lru_cache(maxsize=None)
def _powers(slots, budget):
    if not slots:
        return ((),)
    return tuple((a, *tail) for a in range(budget + 1) for tail in _powers(slots - 1, budget - a))


def _difference(left, right):
    return tuple(a - b for a, b in zip(left, right))


def _act(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector)) for row in matrix)


def _multiply(left, right):
    return tuple(_act(tuple(zip(*right)), row) for row in left)


def _matrix_group(generators, rank):
    identity = tuple(tuple(int(i == j) for j in range(rank)) for i in range(rank))
    queue = [identity]
    by_residue = {identity: identity}
    for member in queue:
        for generator in generators:
            candidate = _multiply(generator, member)
            residue = tuple(tuple(x % 3 for x in row) for row in candidate)
            if residue not in by_residue:
                by_residue[residue] = candidate
                queue.append(candidate)
            elif by_residue[residue] != candidate:
                # A finite subgroup of GL(L) injects modulo 3. A nonidentity
                # matrix congruent to 1 has infinite order by binomial expansion.
                raise ValueError("the lattice matrices do not generate a finite group")
    return tuple(queue)


def _extend(flat, equations):
    """Intersect with more equations, returning canonical augmented RREF rows."""
    rows = {next(i for i, c in enumerate(row[:-1]) if c): row for row in flat}
    for equation in equations:
        row = tuple(map(Fraction, equation))
        for pivot, old in rows.items():
            if row[pivot]:
                row = tuple(a - row[pivot] * b for a, b in zip(row, old))
        pivot = next((i for i, c in enumerate(row[:-1]) if c), None)
        if pivot is None:
            if row[-1]:
                return None
            continue
        row = tuple(c / row[pivot] for c in row)
        for k, old in rows.items():
            if old[pivot]:
                rows[k] = tuple(a - old[pivot] * b for a, b in zip(old, row))
        rows[pivot] = row
    return tuple(rows[k] for k in sorted(rows))


def _affine_characters(flat, slots, rank):
    variables = slots * rank
    pivots = {next(i for i, c in enumerate(row[:-1]) if c): row for row in flat}
    free = tuple(i for i in range(variables) if i not in pivots)
    linear = []
    for i in range(variables):
        if i in pivots:
            row = pivots[i]
            linear.append((row[-1], *(-row[j] for j in free)))
        else:
            linear.append((0, *(int(i == j) for j in free)))
    return tuple(tuple(linear[i * rank + j] for j in range(rank)) for i in range(slots)), len(free)


def _register_table(characters, monomials, rank, free):
    """Combine monomials identical on a flat, using one representative each."""
    result = {}
    for powers in monomials:
        key = tuple(tuple(sum(a * characters[i][j][k] for i, a in enumerate(powers) if a)
                          for k in range(free + 1)) for j in range(rank))
        result.setdefault(key, powers)
    return result


def _translate(key, exponent):
    return tuple((row[0] + a, *row[1:]) for row, a in zip(key, exponent))


def _point(characters, free, parameter):
    vector = (1, *(parameter**j for j in range(1, free + 1)))
    return tuple(tuple(Fraction(sum(a * b for a, b in zip(row, vector))) for row in character)
                 for character in characters)


def _rows_for_collision(weights, difference, rank):
    return tuple(tuple(a if j == k else 0 for a in weights for j in range(rank)) + (difference[k],)
                 for k in range(rank))


def _generic_point(characters, shifted_keys, free):
    # Each unintended collision would give a nonzero polynomial of degree
    # at most 'free' on the curve (s,s^2,...). Avoid its finitely many roots.
    for parameter in range(free * comb(len(shifted_keys), 2) + 1):
        powers = (1, *(parameter**j for j in range(1, free + 1)))
        specialized = {tuple(sum(a * b for a, b in zip(row, powers)) for row in key) for key in shifted_keys}
        if len(specialized) == len(shifted_keys):
            return _point(characters, free, parameter)
    raise RuntimeError("failed to avoid a finite union of collision subspaces")


@lru_cache(maxsize=None)
def _ordered_permutations(slots, order):
    """Build cycles of allowed lengths instead of scanning all permutations."""
    result = []
    permutation = [0] * slots

    def complete(remaining):
        if not remaining:
            result.append(tuple(permutation))
            return
        for length in range(1, len(remaining) + 1):
            if order % length:
                continue
            for tail in permutations(remaining[1:], length - 1):
                cycle = (remaining[0], *tail)
                for left, right in zip(cycle, (*tail, remaining[0])):
                    permutation[left] = right
                complete(tuple(i for i in remaining if i not in cycle))

    complete(tuple(range(slots)))
    return tuple(result)


class PriceProblem:
    """An orbit-reading tuple with a common Laurent denominator."""

    def __init__(self, numerators, denominator=None, *, rank=None, galois_generators=(), field=sp.QQ):
        numerators = tuple(dict(p) for p in numerators)
        denominator = None if denominator is None else dict(denominator)
        all_exponents = [a for p in numerators for a in p]
        if denominator is not None:
            all_exponents.extend(denominator)
        if rank is None:
            rank = len(all_exponents[0]) if all_exponents else 0
        if not isinstance(rank, int) or rank < 0 or any(
            len(a) != rank or any(not isinstance(x, (int, sp.Integer)) for x in a) for a in all_exponents
        ):
            raise ValueError("all exponents must be integer tuples of the lattice rank")
        if not field.is_Field or not field.is_Exact or field.characteristic() != 0:
            raise ValueError("an exact coefficient field of characteristic zero is required")
        self.field = field
        self.rank = rank
        self.zero = (0,) * rank
        denominator = {self.zero: 1} if denominator is None else denominator
        polynomials = []
        for sparse in (denominator, *numerators):
            if any(isinstance(c, float) or isinstance(c, sp.Basic) and c.has(sp.Float) for c in sparse.values()):
                raise ValueError("Laurent coefficients must be exact")
            coefficients = {tuple(map(int, a)): field.convert(c) for a, c in sparse.items()}
            polynomials.append({a: c for a, c in coefficients.items() if c})
        if not polynomials[0]:
            raise ValueError("the common denominator must be nonzero")
        self.denominator, *self.numerators = self._primitive(polynomials)
        self.support = tuple(sorted(set().union(self.denominator, *self.numerators)))
        annihilator = sp.Matrix(self.support).nullspace() if rank else ()
        self.annihilator = tuple(tuple(map(Fraction, row)) for row in annihilator)
        self.support_rank = rank - len(self.annihilator)
        matrices = []
        for data in galois_generators:
            matrix = sp.ImmutableMatrix(data)
            if matrix.shape != (rank, rank) or any(not x.is_Integer for x in matrix) or abs(matrix.det()) != 1:
                raise ValueError("Galois generators must be invertible integer lattice matrices")
            matrices.append(tuple(tuple(map(int, matrix.row(i))) for i in range(rank)))
        self.generators = tuple(dict.fromkeys(matrices))
        if any(not self._observable(_act(g, a)) for g, a in product(self.generators, self.support)):
            raise ValueError("lattice matrices must preserve the observable character span")
        self.group = _matrix_group(self.generators, rank)
        if len(self.denominator) == 1:
            (exponent, coefficient), = self.denominator.items()
            self.laurent = tuple({_difference(a, exponent): field.quo(c, coefficient) for a, c in p.items()}
                                 for p in self.numerators)
        else:
            self.laurent = None

    def _primitive(self, polynomials):
        if not self.rank:
            return tuple(polynomials)
        support = set().union(*polynomials)
        lowest = tuple(min(a[i] for a in support) for i in range(self.rank))
        variables = sp.symbols(f"v0:{self.rank}")
        ordinary = tuple(sp.Poly.from_dict({_difference(a, lowest): c for a, c in p.items()}, variables,
                                          domain=self.field) for p in polynomials)
        common = ordinary[0]
        for polynomial in ordinary[1:]:
            common = common.gcd(polynomial)
        quotients = tuple(p.exquo(common).rep.to_dict() for p in ordinary)
        base = min(set().union(*quotients))
        return tuple({_difference(a, base): c for a, c in p.items()} for p in quotients)

    def _observable(self, character):
        return not any(sum(a * b for a, b in zip(row, character)) for row in self.annihilator)

    def _equivariant_flats(self, slots):
        # Stability under each generator is enough. Numbering the copies of
        # each character along its orbit can realize each permutation order.
        observable = [((0,) * (i * self.rank) + row + (0,) * ((slots - i - 1) * self.rank + 1))
                      for i in range(slots) for row in self.annihilator]
        flats = {_extend((), observable)}
        identity = self.group[0]
        for generator in self.generators:
            if generator == identity:
                continue
            order = 1
            power = generator
            while power != identity:
                power = _multiply(generator, power)
                order += 1
            extended = set()
            for permutation in _ordered_permutations(slots, order):
                equations = []
                for i, j in enumerate(permutation):
                    for row in range(self.rank):
                        equation = [0] * (slots * self.rank + 1)
                        for column in range(self.rank):
                            equation[i * self.rank + column] += generator[row][column]
                        equation[j * self.rank + row] -= 1
                        equations.append(equation)
                for flat in flats:
                    result = _extend(flat, equations)
                    if result is not None:
                        extended.add(result)
            flats = extended
        return tuple(sorted(flats))

    def _decoder(self, register_table, slots, polynomial):
        field = self.field
        if polynomial:
            zero_key = tuple((0,) * len(row) for row in next(iter(register_table)))
            outputs = []
            for reading in self.laurent:
                output = {}
                for a, c in reading.items():
                    key = _translate(zero_key, a)
                    if key not in register_table:
                        return None
                    output[register_table[key]] = field.to_sympy(c)
                outputs.append(output)
            return {(0,) * slots: sp.Integer(1)}, tuple(outputs)

        monomials = tuple(register_table)
        d = len(monomials)
        equations = {}
        for i, numerator in enumerate(self.numerators):
            for j, monomial in enumerate(monomials):
                for a, coefficient in self.denominator.items():
                    equations.setdefault((i, _translate(monomial, a)), {})[(i + 1) * d + j] = coefficient
                for a, coefficient in numerator.items():
                    equations.setdefault((i, _translate(monomial, a)), {})[j] = -coefficient
        matrix = DomainMatrix(dict(enumerate(equations.values())), (len(equations), (len(self.numerators) + 1) * d), field)
        kernel = matrix.nullspace()
        if not kernel.shape[0]:
            return None
        vector = kernel.to_list()[0]
        # With distinct monomials and nonzero Q, B=0 would force all P_i B/Q=0 too.
        normalizer = next(c for c in vector[:d] if c)
        register_powers = tuple(register_table.values())
        blocks = tuple({powers: field.to_sympy(field.quo(c, normalizer))
                        for powers, c in zip(register_powers, vector[start:start + d]) if c}
                       for start in range(0, len(vector), d))
        return blocks[0], blocks[1:]

    def test_characters(self, characters, degree, *, polynomial=False):
        """Test the specified rational characters and return a decoder, if one exists."""
        if not isinstance(degree, int) or degree < 0:
            raise ValueError("degree must be a nonnegative integer")
        characters = tuple(tuple(a) for a in characters)
        if any(isinstance(x, (float, sp.Float)) for a in characters for x in a):
            raise ValueError("character coordinates must be exact rationals")
        characters = tuple(tuple(map(Fraction, a)) for a in characters)
        if any(len(a) != self.rank for a in characters):
            raise ValueError("character length must equal the lattice rank")
        if any(not self._observable(a) for a in characters):
            return None
        counts = Counter(characters)
        if any(Counter(_act(g, a) for a in characters) != counts for g in self.generators):
            return None
        if polynomial and self.laurent is None:
            return None
        table = _register_table(tuple(tuple((x,) for x in a) for a in characters),
                                _powers(len(characters), degree), self.rank, 0)
        answer = self._decoder(table, len(characters), polynomial)
        return None if answer is None else PriceWitness(characters, *answer)

    def _find_polynomial(self, slots, monomials, initial):
        required = sorted(set().union(*self.laurent) - {self.zero})
        if len(required) >= len(monomials):
            return None
        choices = {a: tuple(_rows_for_collision(powers, a, self.rank) for powers in monomials if any(powers))
                   for a in required}
        seen = set(initial)
        queue = list(initial)
        while queue:
            flat = queue.pop()
            best = None
            for equations in choices.values():
                branches = set()
                satisfied = False
                for rows in equations:
                    intersection = _extend(flat, rows)
                    if intersection == flat:
                        satisfied = True
                        break
                    if intersection is not None:
                        branches.add(intersection)
                if satisfied:
                    continue
                if best is None or len(branches) < len(best):
                    best = branches
                if not branches:
                    break
            if best is None:
                characters, free = _affine_characters(flat, slots, self.rank)
                table = _register_table(characters, monomials, self.rank, free)
                return PriceWitness(_point(characters, free, 0), *self._decoder(table, slots, True))
            queue.extend(sorted(best - seen, reverse=True))
            seen.update(best)
        return None

    def _find_rational(self, slots, monomials, initial):
        # Each true equality pattern is generic on its intersection of
        # collision subspaces. Visit those intersections once by RREF.
        differences = {_difference(a, b) for a, b in product(self.support, repeat=2)}
        weights = {_difference(a, b) for a, b in combinations(monomials, 2)}
        collisions = sorted({_extend((), _rows_for_collision(w, d, self.rank))
                             for w, d in product(weights, differences)})
        seen = set(initial)
        queue = deque(initial)
        while queue:
            flat = queue.popleft()
            characters, free = _affine_characters(flat, slots, self.rank)
            table = _register_table(characters, monomials, self.rank, free)
            answer = self._decoder(table, slots, False)
            if answer is not None:
                shifted = {_translate(key, a) for key, a in product(table, self.support)}
                return PriceWitness(_generic_point(characters, shifted, free), *answer)
            for equations in collisions:
                intersection = _extend(flat, equations)
                if intersection is not None and intersection not in seen:
                    seen.add(intersection)
                    queue.append(intersection)
        return None

    def find(self, dimension, degree, *, polynomial=False):
        """Find a witness at the given register dimension and degree, or return None."""
        if any(not isinstance(x, int) or x < 0 for x in (dimension, degree)):
            raise ValueError("register dimension and degree must be nonnegative integers")
        if ((polynomial and self.laurent is None) or dimension < self.support_rank
                or (not degree and self.support_rank)):
            return None
        monomials = _powers(dimension, degree)
        initial = self._equivariant_flats(dimension)
        if polynomial:
            return self._find_polynomial(dimension, monomials, initial)
        return self._find_rational(dimension, monomials, initial)

    def minimum(self, degree, *, polynomial=False):
        """Find a witness of least dimension, or None if no dimension works."""
        if not isinstance(degree, int) or degree < 0:
            raise ValueError("degree must be a nonnegative integer")
        if (polynomial and self.laurent is None) or (not degree and self.support_rank):
            return None
        support = set().union(*self.laurent) if polynomial else self.support
        upper = len({_act(g, a) for g, a in product(self.group, support)} - {self.zero})
        for dimension in range(self.support_rank, upper + 1):
            wanted = self.find(dimension, degree, polynomial=polynomial)
            if wanted is not None:
                return wanted
        return None

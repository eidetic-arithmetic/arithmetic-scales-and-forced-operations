"""Check both signs of the integral identity in crossing-probes.tex, Section 2.

A bit mask represents an ordered exterior monomial. Each entry sums
all assignments of the labelled slots to toggled modes and to modes
that are first removed and then added back. This calculation uses no
contractions between the two products until ordinary matrix multiplication.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb
from time import perf_counter


def modes(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def states(limit):
    result = [(0, 0)]
    for n in range((limit + 1) // 2):
        size = 2 * n + 1
        result.extend((mask | (1 << n), weight + size)
                      for mask, weight in result[:] if weight + size <= limit)
    return sorted(result, key=lambda state: (state[1], state[0]))


@cache
def signed_permutations(size):
    return [(order, (-1) ** sum(a > b for i, a in enumerate(order) for b in order[i + 1:]))
            for order in permutations(range(size))]


@cache
def field(n, j, creation):
    return comb(n, j) if creation else (-1) ** j * comb(n + j, j)


@cache
def coefficients(label, create, annihilate):
    # Normal ordering gives a determinant. Keep the U coefficients as
    # a polynomial in the sum of the reduced labels until taking residue.
    descriptors = tuple((n, True) for n in modes(create)) + tuple((n, False) for n in modes(annihilate))
    direct = 0
    residue_polynomial = [0] * (sum(label) + 1)
    for order, sign in signed_permutations(len(label)):
        product = sign
        polynomial = [sign]
        for a, index in zip(label, order):
            n, creation = descriptors[index]
            product *= field(n, a, creation)
            row = [comb(a, j) * field(n, j, creation) for j in range(a + 1)]
            extended = [0] * (len(polynomial) + a)
            for i, coefficient in enumerate(polynomial):
                for j, factor in enumerate(row):
                    extended[i + j] += coefficient * factor
            polynomial = extended
        direct += product
        for j, coefficient in enumerate(polynomial):
            residue_polynomial[j] += coefficient
    return direct, residue_polynomial


def entries(label, h, source, target):
    source_mask, source_weight = source
    target_mask, target_weight = target
    size = len(label)
    mandatory_create = target_mask & ~source_mask
    mandatory_annihilate = source_mask & ~target_mask
    remaining = size - (source_mask ^ target_mask).bit_count()
    if remaining < 0 or remaining % 2:
        return 0, 0
    direct = residue = 0
    for common in combinations(modes(source_mask & target_mask), remaining // 2):
        shared = sum(1 << n for n in common)
        create = mandatory_create | shared
        annihilate = mandatory_annihilate | shared
        mask = source_mask
        sign = 1
        for n in reversed(tuple(modes(annihilate))):
            bit = 1 << n
            sign *= (-1) ** (mask & (bit - 1)).bit_count()
            mask ^= bit
        for n in reversed(tuple(modes(create))):
            bit = 1 << n
            sign *= (-1) ** (mask & (bit - 1)).bit_count()
            mask |= bit
        assert mask == target_mask
        value, polynomial = coefficients(label, create, annihilate)
        direct += sign * value
        # Total z exponent before multiplying by (z-1)^m is
        # (target_weight - source_weight - size)/2 - sum(j_i).
        base = (source_weight - target_weight + size) // 2 - 1
        for j, coefficient in enumerate(polynomial):
            m = h - 1 + j - sum(label)
            q = base + j
            if 0 <= q <= m:
                residue += sign * coefficient * (-1) ** (m - q) * comb(m, q)
    return direct, (-1) ** (comb(size, 2) + sum(label)) * residue


def blocks(label, h, inside, extended):
    outgoing_v, outgoing_u, incoming_v, incoming_u = (defaultdict(dict) for _ in range(4))
    for source in inside:
        for target in extended:
            v, u = entries(label, h, source, target)
            if v:
                outgoing_v[source][target] = v
            if u:
                outgoing_u[source][target] = u
            v, u = entries(label, h, target, source)
            if v:
                incoming_v[target][source] = v
            if u:
                incoming_u[target][source] = u
    return outgoing_v, outgoing_u, incoming_v, incoming_u


def commutators(h, energy, cutoff):
    inside = states(energy)
    extended = states(cutoff)
    labels = [tuple(modes(mask)) for mask, weight in states(h) if weight == h]
    operators = {label: blocks(label, h, inside, extended) for label in labels}
    entries_checked = off_energy_checked = off_energy_nonzero = 0
    errors = []
    for a in labels:
        _, from_u, _, to_u = operators[a]
        for b in labels:
            from_v, _, to_v, _ = operators[b]
            for source in inside:
                result = defaultdict(int)
                for intermediate, first in from_v[source].items():
                    for target, second in to_u[intermediate].items():
                        result[target] += first * second
                for intermediate, first in from_u[source].items():
                    for target, second in to_v[intermediate].items():
                        result[target] -= (-1) ** h * first * second
                for target in inside:
                    actual = result[target]
                    expected = int(a == b and source == target)
                    entries_checked += 1
                    if source[1] != target[1]:
                        off_energy_checked += 1
                        off_energy_nonzero += bool(actual)
                    if actual != expected:
                        errors.append((a, b, source, target, actual, expected))
    return len(labels), len(inside), len(extended), entries_checked, off_energy_checked, off_energy_nonzero, errors


def run(h, energy, cutoff, expect_pass=True):
    start = perf_counter()
    labels, inside, extended, entries, off_energy, nonzero, errors = commutators(h, energy, cutoff)
    print(f'{h=} {energy=} {cutoff=} {labels=} {inside=} {extended=} '
          f'{entries=} {off_energy=} {nonzero=} failures={len(errors)} seconds={perf_counter() - start:.3f}', flush=True)
    if errors:
        print(f'first failure {errors[0]}', flush=True)
    if expect_pass and errors:
        raise AssertionError(errors[0])
    if not expect_pass and not errors:
        raise AssertionError('short cutoff unexpectedly passed')
    return entries, off_energy, labels ** 2


if __name__ == '__main__':
    start = perf_counter()
    totals = [0, 0, 0]
    for h in range(1, 20):
        totals = [a + b for a, b in zip(totals, run(h, 10, 10 + h))]
    print(f'totals (entries, off-energy entries, operator pairs) {totals}, seconds={perf_counter() - start:.3f}')
    print('Negative control with cutoff E+h-1')
    run(9, 10, 18, expect_pass=False)
    run(23, 10, 33)

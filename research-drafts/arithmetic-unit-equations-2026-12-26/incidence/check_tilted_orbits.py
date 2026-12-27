"""Exact finite checks for the sign graphs, biased moments and isolation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def sign(character, point):
    return (-1) ** ((character & point).bit_count() % 2)


def adjoin(space, character):
    return space | frozenset(s ^ character for s in space)


def span(characters):
    space = frozenset({0})
    for character in characters:
        space = adjoin(space, character)
    return space


def subspaces(order):
    level = {frozenset({0})}
    result = []
    while level:
        result.extend(sorted(level, key=lambda space: tuple(sorted(space))))
        level = {adjoin(space, character) for space in level
                 for character in range(order) if character not in space}
    return result


def quotient_representatives(characters, kernel):
    return {min(s ^ t for t in kernel) for s in characters}


def dimension(space):
    return len(space).bit_length() - 1


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def coefficient_norm_square(coefficients):
    return sum(dot(a, a) for a in coefficients.values())


def evaluate(coefficients, point):
    return tuple(sum(a[axis] * sign(s, point) for s, a in coefficients.items())
                 for axis in range(2))


def expectation(values, weights):
    return sum(value * weight for value, weight in zip(values, weights))


def check_moments(order, support, basis, C):
    rest = sorted(support - set(basis))
    weight = {}
    for size in range(len(basis) + 1):
        for selected in combinations(basis, size):
            character = 0
            for b in selected:
                character ^= b
            assert character not in weight
            weight[character] = size

    graph = {j: {s: {t for t in rest if weight.get(s ^ t) == j} for s in rest}
             for j in (1, 2)}
    assert max(map(len, graph[1].values())) <= 2 * C
    codegree_types = set()
    for s, t in combinations(rest, 2):
        common = graph[2][s] & graph[2][t]
        if common:
            difference_weight = weight[s ^ t]
            assert difference_weight in (2, 4)
            assert len(common) <= (6 if difference_weight == 4 else 4 * C)
            codegree_types.add(difference_weight)
        assert len(common) <= 8 * C
    for s in rest:
        row_sum = sum(len(graph[2][s] & graph[2][t]) for t in rest)
        assert row_sum <= (1 + 8 * C) * len(support)

    coefficients = {s: ((17 * s + 2) % 13 - 6, (7 * s + 3) % 11 - 5)
                    for s in support | {0}}
    basis_coefficients = {b: coefficients[b] for b in basis}
    rest_coefficients = {s: coefficients[s] for s in rest}
    N = len(support)
    norm_square = coefficient_norm_square(coefficients)
    axis = max(range(2), key=lambda i: sum(abs(a[i]) for a in basis_coefficients.values()))
    epsilon = {b: 1 if coefficients[b][axis] >= 0 else -1 for b in basis}
    U = tuple(sum(epsilon[b] * coefficients[b][i] for b in basis) for i in range(2))
    delta = Fraction(2, 7)
    fair = Fraction(1, order)
    assert fair * sum(dot(evaluate(coefficients, g), evaluate(coefficients, g))
                      for g in range(order)) == norm_square

    for direction in (-1, 1):
        masses = [fair for _ in range(order)]
        predicted = {0: Fraction(1)}
        for b in basis:
            bias = direction * delta * epsilon[b]
            for g in range(order):
                masses[g] *= 1 + bias * sign(b, g)
            predicted.update({s ^ b: bias * moment for s, moment in list(predicted.items())})
        assert sum(masses) == 1
        moments = {s: expectation([sign(s, g) for g in range(order)], masses)
                   for s in range(order)}
        assert moments == {s: predicted.get(s, 0) for s in range(order)}

        def moments_of(part):
            values = [evaluate(part, g) for g in range(order)]
            mean = tuple(expectation([value[i] for value in values], masses) for i in range(2))
            second = expectation([dot(value, value) for value in values], masses)
            return mean, second, second - dot(mean, mean)

        mean, _, variance = moments_of(coefficients)
        mean_b, _, variance_b = moments_of(basis_coefficients)
        mean_t, second_t, variance_t = moments_of(rest_coefficients)
        assert mean_b == tuple(direction * delta * value for value in U)
        assert mean == tuple(coefficients[0][i] + mean_b[i] + mean_t[i] for i in range(2))
        assert variance_b == (1 - delta**2) * coefficient_norm_square(basis_coefficients)
        assert dot(mean_t, mean_t) <= delta**4 * N * norm_square
        assert variance <= 2 * (variance_b + variance_t)

        off_diagonal = Counter()
        for s, t in combinations(rest, 2):
            j = weight.get(s ^ t)
            if j is not None:
                off_diagonal[min(j, 3)] += 2 * dot(coefficients[s], coefficients[t]) * moments[s ^ t]
        assert second_t == coefficient_norm_square(rest_coefficients) + sum(off_diagonal.values())
        assert abs(off_diagonal[1]) <= 2 * C * delta * norm_square
        assert off_diagonal[2] ** 2 <= delta**4 * (1 + 8 * C) * N * norm_square**2
        assert abs(off_diagonal[3]) <= delta**3 * N * norm_square
    return codegree_types


def construct_projector(order, support_with_zero, character, kernel, C, k):
    dual_points = [g for g in range(order) if all(sign(s, g) == 1 for s in kernel)]
    differences = quotient_representatives((s ^ character for s in support_with_zero), kernel) - {0}
    independent_classes = []
    for difference in sorted(differences):
        for index, (selected, generated) in enumerate(independent_classes):
            if difference not in generated:
                selected.append(difference)
                independent_classes[index] = selected, adjoin(generated, difference)
                break
        else:
            independent_classes.append(([difference], adjoin(kernel, difference)))
    assert len(independent_classes) <= 2 * C
    shifts = [next(g for g in dual_points if all(sign(s, g) == -1 for s in selected))
              for selected, _ in independent_classes]
    shifts += [0] * (k - len(shifts))
    assert len(shifts) == k
    operator = {0: 1}
    for h in shifts:
        translated = {g ^ h: sign(character, h) * value for g, value in operator.items()}
        operator = {g: operator.get(g, 0) + translated.get(g, 0)
                    for g in operator.keys() | translated.keys()}
    action = {s: sum(value * sign(s, g) for g, value in operator.items())
              for s in support_with_zero}
    assert action == {s: (2**k if s == character else 0) for s in support_with_zero}
    return shifts, action


def check_projection(order, support_with_zero, spaces, C, marked):
    original_kernel = frozenset({0})
    k = 4 * C + 1
    original = {s: construct_projector(order, support_with_zero, s, original_kernel, C, k)[1]
                for s in sorted(support_with_zero - {0})}
    W = span([marked])

    def score(candidate):
        projected_size = len(quotient_representatives(support_with_zero, candidate))
        return -2 * C * dimension(candidate) - projected_size

    kernel = max((space for space in spaces if W <= space), key=score)
    assert dimension(kernel) <= 2 * dimension(W)
    classes = Counter(min(s ^ t for t in kernel) for s in support_with_zero)
    assert sum(size for size in classes.values() if size > 1) <= 2 * C * dimension(kernel)
    for larger in spaces:
        if kernel <= larger:
            further_loss = len(classes) - len(quotient_representatives(support_with_zero, larger))
            assert further_loss <= 2 * C * (dimension(larger) - dimension(kernel))
    projected = [s for s in sorted(support_with_zero - {0}) if classes[min(s ^ t for t in kernel)] == 1]
    assert projected
    for s in projected:
        assert s not in kernel
        shifts, action = construct_projector(order, support_with_zero, s, kernel, 2 * C, k)
        assert action == original[s]
        assert all(sign(t, u) == 1 for t in W for u in span(shifts))
    return len(projected)


def check_case(order, basis, support, marked):
    assert len(span(basis)) == 2 ** len(basis) and set(basis) <= support and 0 not in support
    support_with_zero = support | {0}
    spaces = subspaces(order)
    losses = {space: len(support_with_zero) - len(quotient_representatives(support_with_zero, space))
              for space in spaces}
    C = max((loss + dimension(space) - 1) // dimension(space)
            for space, loss in losses.items() if dimension(space))
    for difference in range(1, order):
        ordered = sum(s ^ difference in support_with_zero for s in support_with_zero)
        assert ordered == 2 * losses[span([difference])] <= 2 * C
    types = check_moments(order, support, basis, C)
    isolated = check_projection(order, support_with_zero, spaces, C, marked)
    return types, isolated


if __name__ == "__main__":
    first_basis = (1, 2, 4, 8)
    first = set(first_basis) | {3, 5, 6, 7, 10, 12, 15, 32, 36, 45, 53} | set(range(16, 32))
    second_basis = (3, 5, 9)
    second = set(second_basis) | {1, 6, 7, 10, 14, 16, 17, 20, 22, 24, 28, 30}
    first_types, first_isolations = check_case(64, first_basis, first, 1)
    second_types, second_isolations = check_case(32, second_basis, second, 3)
    assert first_types | second_types == {2, 4}
    print(f"Verified both sign graphs and both exact tilted moments on two supports, plus "
          f"{first_isolations + second_isolations} projected isolations.")

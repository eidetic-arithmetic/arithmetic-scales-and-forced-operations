"""Check the weight-one tensor slice using the two-generator exterior algebra."""

from fractions import Fraction
from itertools import product


def zeros(rows, cols):
    return [[0] * cols for _ in range(rows)]


def multiply(left, right):
    result = zeros(len(left), len(right[0]))
    for row, weights in zip(result, left):
        for weight, right_row in zip(weights, right):
            if weight:
                for j, value in enumerate(right_row):
                    row[j] += weight * value
    return result


def paste(target, block, row, col):
    for i, values in enumerate(block, row):
        target[i][col:col + len(values)] = values


def rank(matrix, prime):
    rows = [[value % prime if prime else Fraction(value) for value in row]
            for row in matrix]
    pivots = {}
    for row in rows:
        for j, value in enumerate(row):
            if not value:
                continue
            if j not in pivots:
                inverse = pow(value, -1, prime) if prime else 1 / value
                pivots[j] = [(x * inverse) % prime if prime else x * inverse
                             for x in row]
                break
            for k in range(j, len(row)):
                row[k] -= value * pivots[j][k]
                if prime:
                    row[k] %= prime
    return len(pivots)


def exterior(coefficients, source, target, create):
    matrix = zeros(len(target), len(source))
    for column, mask in enumerate(source):
        for mode, coefficient in enumerate(coefficients):
            bit = 1 << mode
            image = mask ^ bit
            if image in target and bool(image & bit) == create:
                sign = (-1) ** (mask & (bit - 1)).bit_count()
                matrix[target.index(image)][column] += sign * coefficient
    return matrix


def lift(matrix, slot, source, target):
    return [
        [matrix[dst[slot]][src[slot]]
         if dst[:slot] == src[:slot] and dst[slot + 1:] == src[slot + 1:] else 0
         for src in source]
        for dst in target
    ]


def toeplitz(coefficients, dimension):
    return [[coefficients[i - j] if 0 <= i - j < len(coefficients) else 0
             for j in range(dimension)]
            for i in range(dimension + len(coefficients) - 1)]


def slice_matrices(alpha, point, slots, wrong_order=False, scalar=False):
    # Bitmasks encode wedge basis elements. The negative labels are B padding.
    R, A, B = (1, 2), (3,), (0, -1, -2)
    X = exterior(alpha, A, R, create=False)
    Y = exterior(point, R, A, create=True)
    Z = exterior(point, B, R, create=True)
    W = exterior(alpha, R, B, create=False)
    if scalar:
        # Two width-one factors let us run the full t=8 amplification.
        R = A = B = (0,)
        X, Y = [[alpha[0]]], [[point[0]]]
        Z, W = [[point[1]]], [[alpha[1]]]
    r, a, b = len(R), len(A), len(B)
    pairing = sum(u * v for u, v in zip(alpha, point))
    XY, ZW = multiply(X, Y), multiply(Z, W)
    assert all(XY[i][j] + ZW[i][j] == pairing * (i == j)
               for i, j in product(range(r), repeat=2))

    def basis(replacements):
        return list(product(*(range(replacements.get(i, b)) for i in range(slots))))

    tensor = basis({})
    components = [basis({i: r}) for i in range(slots)]
    component_size = len(components[0])
    dimension = slots * component_size
    width = slots * a * b ** (slots - 1) + slots * (slots - 1) * r**2 * b ** (slots - 2)
    L, H = zeros(dimension, len(tensor)), zeros(len(tensor), dimension)
    P, prep = zeros(dimension, width), zeros(width, dimension)

    # Build L and H independently through the full tensor space.
    for i, component in enumerate(components):
        paste(L, lift(Z, i, tensor, component), i * component_size, 0)
        paste(H, lift(W, i, component, tensor), 0, i * component_size)
    expected = multiply(L, H)
    for i in range(dimension):
        expected[i][i] -= pairing

    offset = 0
    for i, j in product(range(slots), repeat=2):
        if i == j:
            middle = basis({i: a})
            first = lift(Y, i, components[j], middle)
            second = lift([[-value for value in row] for row in X], i, middle, components[i])
        else:
            middle = basis({i: r, j: r})
            first = lift(Z, i, components[j], middle)
            # Reverse the intermediate slot order in just one factor as a control.
            ordered = middle
            if wrong_order and (i, j) == (0, 1):
                ordered = [(state[1], state[0], *state[2:]) for state in middle]
            second = lift(W, j, ordered, components[i])
        paste(prep, first, offset, j * component_size)
        paste(P, second, i * component_size, offset)
        offset += len(middle)
    assert offset == width
    return P, prep, expected, pairing, len(tensor), L, H


def run():
    coordinates = ((1, 0), (0, 1))
    signed = (((-1, 1), (1, 1)), ((-1, 1), (1, 0)), ((2, -3), (3, 2)),
              ((2, -3), (1, -1)), ((0, -1), (-1, 0)))
    samples = tuple(product(coordinates, repeat=2)) + signed
    for slots in (2, 3, 8):
        for alpha, point in samples:
            P, prep, expected, pairing, tensor_size, L, H = slice_matrices(alpha, point, slots, scalar=(slots == 8))
            dimension = len(P)
            actual = multiply(P, prep)
            # The coordinate pairs check the integral bilinear identity coefficientwise.
            assert actual == expected, (slots, alpha, point)
            J_alpha, J_point = toeplitz(alpha, dimension), toeplitz(point, dimension)
            full_P = [row + list(extra) + [0] * len(J_point)
                      for row, extra in zip(P, zip(*J_alpha))]
            full_prep = prep + zeros(len(J_alpha), dimension) + J_point
            assert multiply(full_P, full_prep) == actual
            reverse_product = multiply(H, L)
            for i in range(tensor_size):
                reverse_product[i][i] -= pairing
            for prime in (None, 2, 3, 5):
                assert rank(J_alpha, prime) == rank(J_point, prime) == dimension
                assert rank(full_P, prime) == rank(full_prep, prime) == dimension
                observed = rank(actual, prime)
                reduced_pairing = pairing % prime if prime else pairing
                if reduced_pairing:
                    assert observed >= dimension - tensor_size
                    assert dimension - observed == tensor_size - rank(reverse_product, prime)
                else:
                    assert observed <= tensor_size

        if slots == 8:
            assert 8 * tensor_size == dimension
            print(f"t=8: {len(samples)} pairs over Q, F2, F3, F5 meet the 1/8 and 7/8 bounds")
            continue
        P, prep, expected, *_ = slice_matrices((1, 0), (1, 0), slots, wrong_order=True)
        assert any((a - b) % 2 for row, ref in zip(multiply(P, prep), expected)
                   for a, b in zip(row, ref))
        print(f"t={slots}: {len(samples)} pairs over Q, F2, F3, F5; wrong slot order detected")


if __name__ == "__main__":
    run()

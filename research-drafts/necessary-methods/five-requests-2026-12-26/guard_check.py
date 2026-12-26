"""Check Weyl compression identities over small prime fields."""

from collections import defaultdict
from math import isqrt


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def solve(matrix, rhs, field):
    rows = [row + [value] for row, value in zip(matrix, rhs)]
    for col in range(len(rows)):
        pivot = next(row for row in range(col, len(rows)) if rows[row][col] % field)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        inverse = pow(rows[col][col], -1, field)
        rows[col] = [value * inverse % field for value in rows[col]]
        for row, line in enumerate(rows):
            if row != col:
                rows[row] = [
                    (value - line[col] * pivot_value) % field
                    for value, pivot_value in zip(line, rows[col])
                ]
    return [row[-1] for row in rows]


def product(left, right, field):
    return [
        [sum(a * b for a, b in zip(row, col)) % field for col in zip(*right)]
        for row in left
    ]


def check(p, q, n, field):
    assert prime(field) and (field - 1) % n == 0
    z = next(z for z in range(2, field) if len({pow(z, j, field) for j in range(n)}) == n
             and pow(z, n, field) == 1)
    roots = [pow(z, j, field) for j in range(n)]
    inv_n = pow(n, -1, field)
    a, b = 2, 3
    h = p + q
    cols = list(range(n - 8 * h, n - 4 * h))
    high_exponents = range(n - q, n)

    def twisted(left, right):
        result = defaultdict(int)
        for (s, t), multiplier in left.items():
            for (u, v), value in right.items():
                shift_wraps, shift = divmod(s + u, n)
                clock_wraps, clock = divmod(t + v, n)
                result[shift, clock] += (
                    multiplier * value * roots[t * u % n]
                    * a**shift_wraps * b**clock_wraps
                )
        return {pair: value % field for pair, value in result.items() if value % field}

    def split(coeffs):
        result = [[0] * n for _ in range(n)]
        for (shift, clock), value in coeffs.items():
            for col in range(n):
                row = (col + shift) % n
                result[row][col] = (result[row][col] + value * roots[col * clock % n]) % field
        return result

    # Exercise the defining twists, including wraps absent in the corrected product.
    assert twisted({(0, 1): 1}, {(1, 0): 1}) == {(1, 1): z}
    assert twisted({(n - 1, 0): 1}, {(1, 0): 1}) == {(0, 0): a}
    assert twisted({(0, n - 1): 1}, {(0, 1): 1}) == {(0, 0): b}

    def encode(b_matrix):
        evaluations = [[roots[j * u % n] for u in range(q)] for j in range(q)]
        encoding = {}
        for shift in range(1, h + 1):
            values = [
                b_matrix[j + shift - q][j] if q <= j + shift < h else 0
                for j in range(q)
            ]
            for clock, coeff in enumerate(solve(evaluations, values, field)):
                if coeff:
                    encoding[shift, clock] = coeff
        return encoding

    def pack(t_matrix, guarded):
        diagonals = defaultdict(dict)
        for row, values in enumerate(t_matrix):
            for col, value in zip(cols, values):
                if value:
                    shift = (row - col) % n
                    assert 4 * h + 1 <= shift <= 8 * h + q - 1
                    diagonals[shift][col] = value
        coeffs = {}
        expected = [[0] * n for _ in range(n)]
        for shift, entries in diagonals.items():
            if guarded:
                guard_cols = [(row - shift) % n for row in range(4 * h, 4 * h + q)]
                assert len(set(guard_cols)) == q and entries.keys().isdisjoint(guard_cols)
                system = [[roots[-j * u % n] for j in guard_cols] for u in high_exponents]
                rhs = [
                    -sum(value * roots[-j * u % n] for j, value in entries.items())
                    for u in high_exponents
                ]
                entries.update(zip(guard_cols, solve(system, rhs, field)))
            for col, value in entries.items():
                expected[(col + shift) % n][col] = value
            for clock in range(n):
                coeff = inv_n * sum(
                    value * roots[-col * clock % n] for col, value in entries.items()
                ) % field
                if coeff:
                    assert not guarded or clock < n - q
                    coeffs[shift, clock] = coeff
        assert split(coeffs) == expected
        assert [[expected[row][col] for col in cols] for row in range(q)] == t_matrix
        return coeffs

    def project(matrix):
        return [[matrix[row][col] for col in cols] for row in range(q, h)]

    dense_b = [[(7 + 5 * i + 11 * j + 3 * i * j) % field for j in range(q)] for i in range(p)]
    other_b = [[(2 + 9 * i - 4 * j) % field for j in range(q)] for i in range(p)]
    dense_t = [[(1 + 5 * i + (i + 3) * j + j * j) % field for j in range(4 * h)]
               for i in range(q)]
    unit_b = [[int(i == j == 0) for j in range(q)] for i in range(p)]
    unit_t = [[int(i == j == 0) for j in range(4 * h)] for i in range(q)]

    for t_matrix, b_matrices in [(dense_t, (dense_b, other_b)), (unit_t, (unit_b,))]:
        packed = pack(t_matrix, guarded=True)
        for b_matrix in b_matrices:
            encoded = encode(b_matrix)
            actual = split(twisted(encoded, packed))
            assert actual == product(split(encoded), split(packed), field)
            assert project(actual) == product(b_matrix, t_matrix, field)

    if q >= 2:
        unguarded = pack(unit_t, guarded=False)
        encoded = encode(unit_b)
        actual = project(split(twisted(encoded, unguarded)))
        expected = product(unit_b, unit_t, field)
        assert project(product(split(encoded), split(unguarded), field)) == expected
        assert actual[0][0] != expected[0][0]

    control = ", unguarded control failed as expected" if q >= 2 else ""
    print(f"p={p}, q={q}, N={n}, field={field}: identities passed{control}")


if __name__ == "__main__":
    for case in [(1, 1, 32, 97), (1, 1, 37, 149), (2, 2, 64, 193),
                 (2, 2, 67, 269), (2, 3, 83, 167), (3, 2, 83, 167)]:
        check(*case)

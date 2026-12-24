"""Construct monomial incidences for the two field-intersection profiles.

Example: python3 -B incidence.py 1,5 5,1,4
The default list works over every characteristic. With --characteristic p
only that field is promised, and the resulting degree bound can be lower.
All variable indices in the printed formula start at one.
"""
import argparse
from collections import Counter
from itertools import islice
from math import comb, isqrt

from alternation_check import design


def normalize(a, b):
    """Return nonnegative lists padded for opposite and paired comparisons."""
    length = max(len(a), len(b))
    a, b = (tuple(x)+(0,)*(length+4-len(x)) for x in (a, b))
    for side, x, y in (("a", a, b), ("b", b, a)):
        for i, n in enumerate(x):
            if type(n) is not int or n < 0:
                raise ValueError(f"{side}{i+1} must be a nonnegative integer")
    for side, x, y in (("a", a, b), ("b", b, a)):
        for i in range(length-1):
            if x[i] == 0 and x[i+1]:
                raise ValueError(f"{side}{i+2} rises after a zero")
            if x[i+1] > y[i]:
                raise ValueError(f"{side}{i+2} exceeds the opposite rise at {i+1}")
    for i in range(1, length, 2):
        if sum(a[i:i+2]) != sum(b[i:i+2]):
            raise ValueError(f"unequal pair sums at {i+1},{i+2}")
    return a, b


def count(degree, s, r, p):
    def mixed(n):
        return comb(n+s+r, n)-comb(n+s, n)-comb(n+r, n)+1
    return mixed(degree)-(mixed(degree//p) if p else 0)


def price(needed, s, r, p):
    lo, hi = 0, 1
    while count(hi, s, r, p) < needed:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if count(mid, s, r, p) >= needed:
            hi = mid
        else:
            lo = mid
    return hi if needed else 0


def powers(n, p):
    degree = price(n, 1, 1, p)
    start = degree//p+1 if p else 2
    return list(islice(((a, t-a) for t in range(start, degree+1)
                        for a in range(1, t)), n))


def blocks(a, b):
    # Group the original construction by the scalar pair it uses. Each group
    # can now use any list of mixed monomials in the allowed degree range.
    sizes = Counter((i, j) for i, j, terms in design(a, b))
    return sizes.items()


def quadratic(a, b):
    rows = []
    top = left = 0
    for i in range(1, len(a)-1, 2):
        r, s, loss = a[i], b[i], a[i]-b[i+1]
        if not r+s:
            break
        if not loss:
            return None
        cells = [(t, t) for t in range(loss-1)]
        cells.extend((loss-1, t) for t in range(loss-1, r))
        cells.extend((t, loss-1) for t in range(loss, s))
        rows.extend((top+u, left+v, 1, 1) for u, v in cells)
        top += loss
        left += loss
    return rows


def reduced(a, b):
    """Forget unused inputs and suppress trailing zeroes."""
    x = (b[1],)+tuple(n for n in a[1:] if n)
    y = (a[1],)+tuple(n for n in b[1:] if n)
    return x, y


def cubic(a, b):
    """The three constructive rows of the small-degree table."""
    x, y = reduced(a, b)
    rev = x > y
    if rev:
        x, y = y, x
    cells = [((0,), v) for v in ((0,), (1,), (0, 0), (0, 1), (1, 1))]
    if (x, y) == ((1, 2, 1, 2, 1), (2, 1, 2, 1, 2)):
        cells.append(((0, 0), (0,)))
    elif x == y == (2, 2, 2, 1, 1):
        cells.append(((1,), (0,)))
    elif (x, y) != ((1, 2, 1, 1, 1), (2, 1, 2, 1, 1)):
        return None
    return [(v, u) for u, v in cells] if rev else cells


def bounds(a, b, p, simultaneous=False, use_cubic=True):
    """For normalized inputs, p=2 when simultaneous=True."""
    defect = sum(a[1:])
    if not defect:
        return 0, 0, []
    cells = quadratic(a, b)
    if cells is not None:
        return 2, 2, [((i,), (j,)) for i, j, _, _ in cells]
    lower = max(3, price(defect, b[1], a[1], p))
    if use_cubic:
        cells = cubic(a, b)
        if cells is not None:
            return 3, 3, cells
        if defect >= 5 and a[1:3] == b[1:3] == (2, 1) and (simultaneous or p != 2):
            lower = max(4, lower)
        for x, y in ((a, b), (b, a)):
            if defect == 6 and x[1] == 2 and y[1] == 1 and sum(x[1:4]) != 5:
                lower = max(4, lower)
    rows = [((i,)*x, (j,)*y) for (i, j), n in blocks(a, b) for x, y in powers(n, p)]
    return lower, max(len(u)+len(v) for u, v in rows), rows


def construct(a, b, characteristic=None):
    """Return the lower bound, realized degree and two index lists per monomial.

    Indices start at zero in the API, with repetition for powers. None means
    one list working over all characteristics. The degree refers to T, with
    zero for the empty list.
    """
    p = 2 if characteristic is None else characteristic
    if type(p) is not int or p < 0 or p == 1 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("characteristic must be zero or prime")
    a, b = normalize(a, b)
    lower, upper, rows = bounds(a, b, p, characteristic is None)
    assert len(rows) == len(set(rows)) == sum(a[1:]) and lower <= upper
    assert all(max(u) < a[0] and max(v) < b[0] for u, v in rows)
    return lower, upper, rows


def sequence(text):
    if text == "-":
        return ()
    return tuple(map(int, text.split(",")))


def factor(name, indices):
    def term(i, n):
        return f"{name}{i+1}"+(f"^{n}" if n > 1 else "")
    return "*".join(term(i, n) for i, n in Counter(indices).items())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b"):
        parser.add_argument(name, type=sequence, help="comma-separated rises, or - for empty")
    parser.add_argument("--characteristic", type=int, help="zero or a prime")
    args = parser.parse_args()
    try:
        lo, hi, cells = construct(args.a, args.b, args.characteristic)
    except ValueError as err:
        parser.error(str(err))
    print("defect", len(cells), "| minimum degree", lo if lo == hi else f"in [{lo}, {hi}]")
    print("Independent z,u,v of lengths", len(cells), (args.a or (0,))[0], (args.b or (0,))[0])
    print("Output (z,u) and (z+T,v), with T =")
    print("("+", ".join(factor("u", u)+"*"+factor("v", v) for u, v in cells)+")")

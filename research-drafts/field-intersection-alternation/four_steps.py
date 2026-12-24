"""Which outer profiles retain (r,q,r-q) and (q,r) at first costs r,q+1?

Necessity in characteristic zero. Successful outputs work in every
characteristic. See four-steps.tex. Rows, terms and indices as in retention.py.
"""
from dataclasses import dataclass

from incidence import normalize, sequence
from retention import Term, formula, model


@dataclass
class Witness:
    outer: list
    inner: list
    # Each inner row adds the corresponding outer rows, and we retain
    # those same sums of the free coordinates on the two sides.
    sums: list


def possible(a, b):
    a, b = normalize(a, b)
    r, q = a[0], b[0]-1
    if not 1 <= q <= r:
        raise ValueError("need 1 <= b1-1 <= a1")
    if b[1] < r or a[1] < q or a[2] < r-q:
        return False
    return not (a[1] == q+1 and b[2] == 1 and b[4] > 0)


def product(i, j):
    return (Term(i, j, 1, 1),)


def witness(a, b):
    """Keep all r left inputs, first q right inputs and r sums of rows."""
    if not possible(a, b):
        raise ValueError("no such retention in characteristic zero")
    a, b = normalize(a, b)
    r, q = a[0], b[0]-1
    if a[1] == q+1 and b[2] == 1:
        # The first r-q+1 inputs share the first right coordinate.
        rows = [product(i, max(0, i-(r-q))) for i in range(r)]
        rows += [product(i, q) for i in range(b[3]+1)]
        sums = [(i,) for i in range(r)]
    else:
        design = model(a, b)
        u, v = design.lengths
        # When one active v is to be dropped, remove a non-first long
        # one. Swap with the last position to put retained variables first.
        if a[1] == q+1:
            omit = next(i for i in range(1, q+1) if v[i] >= 2)
        else:
            omit = q
        rename = {omit: q, q: omit}
        rows = [tuple(Term(i, rename.get(j, j), x, y) for i, j, x, y in row)
                for row in design.rows]

        # When h=1, the first u,v form a single short pair. All
        # additional short pairs use one coupled row each.
        sums = [(0,)]
        for i, length in enumerate(u[1:], 1):
            if length == 1:
                sums.append((next(j for j, row in enumerate(rows)
                                  if any(term.u == i for term in row)),))
        singles = [rows.index(product(i, 0)) for i in range(1, r) if u[i] >= 2]
        extra = [rows.index(product(0, rename.get(j, j)))
                 for j in range(1, len(v)) if v[j] >= 2 and j != omit]
        assert len(extra) <= len(singles)
        sums += [(i, extra[j]) if j < len(extra) else (i,) for j, i in enumerate(singles)]
    assert len(sums) == r
    used = [i for group in sums for i in group]
    assert len(used) == len(set(used))
    inner = [tuple(t for j in group for t in rows[j]) for group in sums]
    assert all(t.v < q for row in inner for t in row)
    return Witness(rows, inner, sums)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=sequence)
    parser.add_argument("b", type=sequence)
    args = parser.parse_args()
    if possible(args.a, args.b):
        result = witness(args.a, args.b)
        for i, row in enumerate(result.outer, 1):
            print(f"T{i} = {formula(row)}")
        print("Keep all u, omit last v. On each side keep these sums of outputs:")
        for group, row in zip(result.sums, result.inner):
            print(" + ".join(str(1+i) for i in group), "with shift", formula(row))
    else:
        print("Impossible in characteristic zero")

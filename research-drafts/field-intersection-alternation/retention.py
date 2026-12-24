"""Retain two prescribed smaller fields in one polynomial incidence.

API. model(a,b) gives integral mixed polynomials with rise profiles a,b.
retain(outer,p,q,d) returns the d output rows to keep with the first
p and q private variables on the two sides, indexed from zero.
capacity(a,b,p,q) is the largest defect with p and q private variables.
See retention.tex for hypotheses and proofs.
"""
from dataclasses import dataclass
from typing import NamedTuple

from incidence import normalize, sequence


class Term(NamedTuple):
    u: int
    v: int
    x: int  # exponent on u
    y: int  # exponent on v


@dataclass
class Model:
    profile: tuple
    lengths: tuple  # distinguished input first, then in decreasing order
    rows: list     # each mixed polynomial is a sum of Terms


def lengths(a, b):
    """A left input is counted by a1, b2, a3, b4, ..."""
    heights = [v if i % 2 == 0 else b[i] for i, v in enumerate(a)]
    return tuple(sum(h > j for h in heights[1:]) for j in range(a[0]))


def model(a, b):
    a, b = normalize(a, b)
    # Canonical forms do not retain extra trailing zeroes.
    profiles = tuple(tuple(x for x in seq if x) for seq in (a, b))
    sizes = lengths(a, b), lengths(b, a)
    rows = []
    h = min((max(side, default=0) for side in sizes))
    if h:
        # When the longest lengths differ the shorter one is odd.
        # Both sides have an input of that exact length.
        def first(side):
            k = side.index(h)
            return (h,)+side[:k]+side[k+1:]
        sizes = tuple(first(side) for side in sizes)
        for i in range(1, h+1):
            rows.append((Term(0, 0, 1, i),) if i == 1 else
                        (Term(0, 0, 1, i), Term(0, 0, i, 1)))

        pending = {}
        for side in (0, 1):
            for s, height in enumerate(sizes[side][1:], 1):
                for j in range(1, (height+1)//2+1):
                    term = Term(0, s, j, 1) if side else Term(s, 0, 1, j)
                    if 2*j <= height:
                        rows.append((term,))
                    elif side == 0:
                        pending.setdefault(j, []).append(term)
                    else:
                        rows.append((pending[j].pop(0), term))
        assert not any(pending.values())
    assert len(rows) == sum(a[1:]) == sum(b[1:])
    return Model(profiles, sizes, rows)


def retain(outer, p, q, d=None):
    """Also record d=0 correctly when one of the two retained inputs is empty."""
    limit = capacity(*outer.profile, p, q)
    if d is None:
        d = limit
    if not 0 <= d <= limit:
        raise ValueError(f"requested defect outside [0,{limit}]")
    ids = [i for i, row in enumerate(outer.rows)
           if all(u < p and v < q for u, v, _, _ in row)]
    assert len(ids) == limit
    return ids[:d]


def capacity(a, b, p, q):
    """Add the maximum possible number of outputs at each pair of rises."""
    a, b = normalize(a, b)
    if not (0 <= p <= a[0] and 0 <= q <= b[0]):
        raise ValueError("requested first rise outside its range")
    if not p or not q:
        return 0
    return sum(min(min(p, a[j+1])+min(q, a[j]),
                   min(q, b[j+1])+min(p, b[j]))
               for j in range(1, len(a)-1, 2))


def middle(a, b, c, x, y, t=None):
    """All m, and intervals of possible triple ranks, for two modular pairs.

    Outer ranks are c+sum(a) and c+sum(b). The two given intersections
    with the middle field have ranks x,y. Minimum middle rank at m is
    x+y-m. With t supplied, return only that triple rank.
    """
    a, b = normalize(a, b)
    if min(c, x, y) < 0 or x > c+sum(a) or y > c+sum(b):
        raise ValueError("invalid ranks")
    choices = {}
    for m in range(max(0, x-a[0], y-b[0]), min(x, y)+1):
        lo = max(0, m-capacity(a, b, x-m, y-m))
        hi = min(c, m)
        if lo <= hi:
            if t is None:
                choices[m] = (lo, hi)
            elif lo <= t <= hi:
                choices[m] = (t, t)
    return choices


def joint(a, b, c, x, y, n, t=None, profile=None):
    """Enumerate feasible m, triple-intersection intervals and total ranks.

    n is the rank of the middle field. Optional profile is for (A join B, M).
    Each returned triple gives m, a closed interval for t and a total rank.
    """
    a, b = normalize(a, b)
    h = c+sum(a)+b[0]
    if profile is not None:
        left, right = normalize(*profile)
    for m, span in middle(a, b, c, x, y, t).items():
        d = x+y-m
        extra = n-d
        for s in range(min(extra, a[0]-x+m, b[0]-y+m)+1):
            if profile is not None:
                if (left[0], right[0]) != (h-d-s, extra-s) or sum(left[1:]) > s:
                    continue
            yield m, span, h+extra-s


def formula(row):
    def term(letter, index, exponent):
        return f"{letter}{index+1}" + ("" if exponent == 1 else f"^{exponent}")
    return " + ".join(term("u", u, x)+"*"+term("v", v, y) for u, v, x, y in row)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=sequence)
    parser.add_argument("b", type=sequence)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--retain", nargs=3, type=int, metavar=("P", "Q", "DEFECT"))
    group.add_argument("--middle", nargs=3, type=int, metavar=("COMMON", "X", "Y"))
    args = parser.parse_args()
    if args.middle:
        c, x, y = args.middle
        choices = middle(args.a, args.b, c, x, y)
        if not choices:
            print("No middle field with both indicated pairs modular")
        for m, (lo, hi) in choices.items():
            print(f"m={m}, triple intersection [{lo},{hi}], middle rank at least {x+y-m}")
    else:
        outer = model(args.a, args.b)
        print("Two fields generated up to algebraic closure by (u,z) and (v,w)")
        for i, row in enumerate(outer.rows, 1):
            print(f"w{i} = z{i} +", formula(row))
        if args.retain:
            p, q, d = args.retain
            ids = retain(outer, p, q, d)
            print(f"keep the first {p} entries of u and {q} of v")
            print("keep positions of z,w", [i+1 for i in ids])

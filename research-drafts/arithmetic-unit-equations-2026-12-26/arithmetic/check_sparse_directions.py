#!/usr/bin/env python3
"""Exact checks for sparse-directions.tex. Only the standard library is used."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


def residue(z, p):
    """Class of z in Q modulo the local integers at p, in [0,1)."""
    den = z.denominator
    power = 1
    while den % p == 0:
        den //= p
        power *= p
    return Q(z.numerator*pow(den,-1,power) % power, power)


def graph_test():
    # Points (i/12,j/12) and steps (u,1/u), u one of ±2, ±3
    # or their reciprocals. A single colour contains both 2 and 3.
    side = 40
    points = [(i,j) for i in range(side) for j in range(side)]
    neighbours = defaultdict(list)
    for x in points:
        for a, prime in ((4,3),(6,2),(24,2),(36,3)):
            b = 144//a
            y = (x[0]+a,x[1]+b)
            if max(y) < side:
                neighbours[x].append((y,prime))
                neighbours[y].append((x,prime))
    edges = [(x,y,p) for x in points for y,p in neighbours[x]]
    primes = (2,3)
    classes = {(x,p):tuple(residue(Q(z,12),p) for z in x)
               for x in points for p in primes}
    paths = 0
    forward = backward = shared = 0

    def walk(vertices, labels, remaining):
        nonlocal paths, forward, backward, shared
        if remaining:
            for dest,p in neighbours[vertices[-1]]:
                walk(vertices+(dest,),labels+(p,),remaining-1)
            return
        start, end = vertices[0], vertices[-1]
        visible = {p for p in primes if classes[start,p] != classes[end,p]}
        assert visible.issubset(labels)
        for j,p in enumerate(labels):
            if p not in labels[j+1:]:
                assert p in visible or p in labels[:j]
                assert classes[end,p] == classes[vertices[j+1],p]
                forward += 1
            elif p not in labels[:j]:
                assert p in labels[j+1:]
                assert classes[start,p] == classes[vertices[j],p]
                backward += 1
            else:
                assert p in labels[:j] and p in labels[j+1:]
                shared += 1
        paths += 1

    for start in points:
        walk((start,),(),4)
    print("Directed edges and four-step walks", len(edges), paths)
    print("Forward, backward, shared marks", forward, backward, shared)


def tree_test():
    pairs = splits = 0
    for depth, words in ((8,[f"{i:08b}" for i in range(256)]),
                         (80,["0"*i+"1"+"0"*(79-i) for i in range(80)]+["0"*80]),
                         (36,[f"{i:036b}" for i in range(145)])):
        pending = [words]
        checked = set()
        while pending:
            current = pending.pop()
            if len(current) < 2:
                continue
            sizes = Counter(w[:j] for w in current for j in range(depth+1))
            node = max((u for u in sizes if 2*sizes[u]>len(current)),key=len)
            c = len(node)
            partition = ([],[],[])
            heads = {}
            for w in current:
                bucket = 1+int(w[c]) if w.startswith(node) else 0
                partition[bucket].append(w)
            assert all(2*len(group) <= len(current) for group in partition)
            pending.extend(partition)
            for (a,L),(b,R) in combinations(enumerate(partition),2):
                for i,j in product(L,R):
                    e = next(k for k in range(depth) if i[k] != j[k])
                    assert e <= c
                    if a:
                        assert e == c and i[:c] == j[:c]
                    else:
                        assert heads.setdefault(i,(e,j[:c])) == (e,j[:c])
                    pair = tuple(sorted((i,j)))
                    assert pair not in checked
                    checked.add(pair)
                    pairs += 1
            splits += 1
        assert len(checked)==len(words)*(len(words)-1)//2
    print("Tree splits and tested pairs", splits, pairs)



def order(z,p):
    assert z
    a = z.numerator
    d = z.denominator
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def local_test():
    primes = [p for p in range(2,401) if all(p % j for j in range(2,p))]
    tests = 0
    tight = 0
    # At a star centre the prime 2 has either a pole or positive
    # order. Leaves agree to an extra t binary digits on the ratio.
    for t in range(1,6):
        owner = 2**t
        for lead in (Q(1,2**t), Q(8)):
            U = [lead*(1+j*owner) for j in range(-12,13)]
            for u,v in combinations(U,2):
                w = u/v
                c1 = 1-w
                c2 = 1-1/w
                arch = abs(c1*c2)
                nonarch = Q(1)
                for p in primes:
                    F = Q(p)**(-order(c1,p)-order(c2,p))
                    nonarch *= F
                    if p==2:
                        assert F <= Q(1,owner**2)
                        tight += F == Q(1,owner**2)
                    else:
                        assert F <= p**(abs(order(u,p))+abs(order(v,p)))
                assert nonarch*arch == 1
                tests += 1
    print("Reciprocal product tests and sharp gains", tests, tight)


if __name__ == "__main__":
    graph_test()
    tree_test()
    local_test()

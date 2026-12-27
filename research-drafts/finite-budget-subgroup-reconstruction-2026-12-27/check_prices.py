"""Exhaustive small checks for marked price reconstruction. Python 3, standard library."""
from itertools import product
from math import gcd, lcm
from fractions import Fraction

def check(moduli):
    A = list(product(*(range(n) for n in moduli)))
    def add(x,y):
        return tuple((a+b)%n for a,b,n in zip(x,y,moduli))
    def order(x):
        return lcm(*(n//gcd(n,a) for a,n in zip(x,moduli)))
    def power(q):
        p = next(d for d in range(2,q+1) if q%d == 0)
        while q%p == 0:
            q //= p
        return p if q==1 else None
    cyclic = {x:frozenset(tuple(k*a%n for a,n in zip(x,moduli))
                          for k in range(order(x))) for x in A}
    groups = {cyclic[A[0]]}
    todo = list(groups)
    while todo:
        B = todo.pop()
        for C in set(cyclic.values()):
            H = frozenset(add(x,y) for x in B for y in C)
            if H not in groups:
                groups.add(H)
                todo.append(H)
    G = list(groups)
    def answer(x,B):
        return lcm(*(sum((Fraction(a*b,n) for a,b,n in zip(x,y,moduli)),
                         Fraction()).denominator for y in B))
    rows = [[answer(x,B) for B in G] for x in A]
    def minimum(binary):
        pairs = [(i,j) for i in range(len(G)) for j in range(i)]
        masks = {sum(1<<k for k,(i,j) in enumerate(pairs)
                     if ((r[i]==1)!=(r[j]==1) if binary else r[i]!=r[j]))
                 for r in rows}
        goal = (1<<len(pairs))-1
        reach = {0}
        for n in range(len(masks)+1):
            if goal in reach:
                return n
            reach = {a|b for a in reach for b in masks}
    primary = {C for C in cyclic.values() if len(C)>1 and power(len(C))}
    maximal = [C for C in primary if not any(C<D for D in primary)]
    full = max(sum(power(len(C))==p for C in maximal)
               for p in {power(len(C)) for C in maximal})
    assert minimum(True)==len(primary)
    assert minimum(False)==full
    print(moduli,len(G),len(primary),full)

if __name__ == '__main__':
    for moduli in [(2,2),(4,2),(4,4),(6,2),(12,),(3,3)]:
        check(moduli)

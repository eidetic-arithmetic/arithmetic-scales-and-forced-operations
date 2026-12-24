"""Small alternating rank profiles, with independent polynomial Jacobian checks."""
from collections import Counter
from itertools import accumulate, product
from random import Random


def compositions(n):
    if n == 0:
        yield ()
    for j in range(1, n+1):
        for t in compositions(n-j):
            yield (j,)+t


def candidates(limit):
    """Generate using only the necessary conditions of the theorem."""
    rows = [x+(0,)*(limit+4-len(x))
            for n in range(limit+1) for x in compositions(n)]
    for a,b in product(rows, repeat=2):
        if any(x > y for p,q in ((a,b),(b,a)) for x,y in zip(p[1:],q)):
            continue
        if any(sum(a[j:j+2]) != sum(b[j:j+2]) for j in range(1,limit,2)):
            continue
        yield a,b


def design(a,b):
    """Each row (i,j,terms) evaluates sum coef*u[i]^r*v[j]^s."""
    n = min(len(a), len(b))
    left, right, centers = [], [], []
    for j in range((n-2)//2):
        loss = a[2*j+1] - b[2*j+2]
        left.extend([j]*(a[2*j]-a[2*j+2]-loss))
        right.extend([j]*(b[2*j]-b[2*j+2]-loss))
        centers.extend([2*j+1]*loss)
    depth = max(left+right+[(k+1)//2 for k in centers]+[0])
    if depth and 2*depth-1 not in centers:
        left.remove(depth)
        right.remove(depth)
        centers.append(2*depth)
    centers.sort(reverse=True)
    nc = len(centers)
    assert (nc+len(left), nc+len(right)) == (a[0],b[0])
    rows = []
    for i,length in enumerate(centers):
        rows.append((i,i,[(1,1)]))
        for k in range(2,length+1):
            rows.append((i,i,[(1,k),(k,1)]))
    for i,length in enumerate(left,nc):
        rows += [(i,0,[(1,k)]) for k in range(1,length+1)]
    for j,length in enumerate(right,nc):
        rows += [(0,j,[(k,1)]) for k in range(1,length+1)]
    assert len(rows) == sum(a[1:]) == sum(b[1:])
    return rows


def arithmetic(binary):
    if binary:
        # GF(128), x^7+x+1. Verify the order of x and all inverses below.
        order = 128

        def mul(a,b):
            c = 0
            while b:
                if b & 1:
                    c ^= a
                a <<= 1
                if a & 128:
                    a ^= 131
                b >>= 1
            return c

        def add(a,b):
            return a ^ b

        def integer(a):
            return a & 1
    else:
        order = 101

        def mul(a,b):
            return (a*b)%order

        def add(a,b):
            return (a+b)%order

        def integer(a):
            return a%order

    times = [[mul(i,j) for j in range(order)] for i in range(order)]
    plus = [[add(i,j) for j in range(order)] for i in range(order)]
    inv = [0]+[row.index(1) for row in times[1:]]
    table = [[1]*order]
    for _ in range(order):
        table.append([times[a][b] for a,b in enumerate(table[-1])])
    if binary:
        assert len({r[2] for r in table}) == 127
    return order, times, plus, integer, inv, table


def sample(rows, sizes, side, steps, field, rng):
    order, times, plus, integer, inv, table = field
    labels = [(i+side)%2 for i in range(steps+1)]
    points = [[rng.randrange(order) for _ in range(sizes[j])] for j in labels]
    columns = [(i,t) for i in range(1,steps) for t in range(len(points[i]))]
    mat = []
    # Differentiate the alternating edge sum directly, holding both ends fixed.
    for u,v,terms in rows:
        partials = Counter()
        for i in range(steps):
            l,r = (i,i+1) if labels[i] == 0 else (i+1,i)
            x,y = points[l][u],points[r][v]
            for j,k in terms:
                sign = (-1)**i
                dx = times[integer(j*sign)][times[table[j-1][x]][table[k][y]]]
                dy = times[integer(k*sign)][times[table[j][x]][table[k-1][y]]]
                partials[l,u] = plus[partials[l,u]][dx]
                partials[r,v] = plus[partials[r,v]][dy]
        mat.append([partials[c] for c in columns])
    pivots = 0
    for j in range(len(columns)):
        for k in range(pivots,len(mat)):
            if mat[k][j]:
                break
        else:
            continue
        mat[pivots],mat[k] = mat[k],mat[pivots]
        pivot = mat[pivots]
        scale = times[integer(-1)][inv[pivot[j]]]
        for k in range(pivots+1,len(mat)):
            multiple = times[scale][mat[k][j]]
            mat[k] = [plus[x][times[multiple][y]] for x,y in zip(mat[k],pivot)]
        pivots += 1
    return pivots+sizes[side]


def test(limit=8):
    cases = list(candidates(limit))
    print("profiles",len(cases),"by defect",sorted(Counter(sum(b[1:]) for _,b in cases).items()))
    rng = Random(241226)
    for binary in (False,True):
        field = arithmetic(binary)
        tests = 0
        for a,b in cases:
            rows = design(a,b)
            for side,seq in enumerate((a,b)):
                final = sum(x > 0 for x in seq)
                for n,dimension in enumerate(accumulate(seq[:final+1]),1):
                    for _ in range(12):
                        actual = sample(rows,(a[0],b[0]),side,n,field,rng)
                        assert actual <= dimension, (seq,n,actual)
                        if actual == dimension:
                            break
                    else:
                        raise AssertionError((a,b,rows,n,side,dimension,actual))
                    tests += 1
        print(field[0],"elements,",tests,"endpoint ranks attained")


if __name__ == "__main__":
    test()

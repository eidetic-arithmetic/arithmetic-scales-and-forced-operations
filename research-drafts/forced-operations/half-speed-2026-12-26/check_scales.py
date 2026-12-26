"""Exact finite witnesses for Arithmetic-Scales.tex. Python 3, standard library.
These test the displayed mechanisms, not the general height theorems.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def sub(a,b,k=1):
    return tuple(x-k*y for x,y in zip(a,b))


def dot(a,b,T):
    return Q(a[0]*b[0],T*T)+a[1]*b[1]*T*T


def reduce2(a,b,T=1):
    """Lagrange reduction with rational squared lengths, determinant one metric."""
    m = abs(det(a,b))
    assert m
    while True:
        if dot(b,b,T)<dot(a,a,T):
            a,b=b,a
        aa,ab=dot(a,a,T),dot(a,b,T)
        if 2*abs(ab)<=aa:
            break
        b=sub(b,a,(ab/aa+Q(1,2))//1)
    assert abs(det(a,b))==m
    return a,b,aa,dot(b,b,T)


def factors(n):
    assert n>0
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p+=1
    if n>1:
        out[n]=1
    return out


def line_turn():
    for t in (2,5,17,43):
        # Matrix sends u to (1/t,0) and its unimodular neighbor to (0,t^2).
        u=(Q(1,t),0)
        w=(0,t*t)
        assert abs(det(u,w))/dot(u,u,1)==t**3
        # Change the integral lift of the neighbor.
        assert abs(det(u,sub(w,u,17)))/dot(u,u,1)==t**3
    print("Slope tangent: four exact t^3 ratios, invariant under changing lift.")


def change_of_winner():
    count=0
    for t in range(1,18):
        for m in range(1,2*t*t+2):
            a,b,l1,l2=reduce2((m,0),(1,1),t)
            lo,hi=sorted([Q(m*m,t*t),Q(t*t)])
            assert lo/2<=l1<=2*lo and hi/2<=l2<=2*hi
            if m<t*t:
                assert a[1]==0
            if m>t*t+Q(1,t*t):
                assert a[0]==a[1]
            if t<=4:
                # Independent enumeration for the first minimum.
                target=min(dot((i*m+j,j),(i*m+j,j),t)
                           for i,j in product(range(-6,7),repeat=2) if (i,j)!=(0,0))
                assert target==l1
            count+=1
    print("Real vs congruence scales:",count,"lattices, both winners and the wall.")


def radicals():
    count=0
    for d in (3,4,5,6,7,8,9):
        odd=d
        while odd%2==0:
            odd//=2
        for x in (odd*j for j in (1,3,5,7,9)):
            m=x**d-2
            if m<=x*x+1:
                continue
            assert gcd(m,2*d)==1
            fs=factors(m)
            assert prod(p**e for p,e in fs.items())==m
            for p,e in fs.items():
                assert pow(x,d,p**e)==2%p**e
                assert gcd(d*pow(x,d-1,p),p)==1
                # One more p-adic digit beyond the entire chosen precision.
                digit=-(m//(p**e))*pow(d*pow(x,d-1,p),-1,p)%p
                assert pow(x+digit*p**e,d,p**(e+1))==2%p**(e+1)
            a,b,l1,l2=reduce2((m,0),(x,1))
            assert abs(det(a,b))==m and det(a,(x,1))==0
            assert l1==x*x+1 and l2/l1>=Q(m*m,(x*x+1)**2)
            count+=1
    print("Changing root selections:",count,"moduli, all local lifts and gap bounds.")


def rank(rows):
    if not rows:
        return 0
    a=[list(map(Q,row)) for row in rows]
    k=0
    for j in range(len(a[0])):
        i=next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[k],a[i]=a[i],a[k]
        for i in range(k+1,len(a)):
            a[i]=sub(a[i],a[k],a[i][j]/a[k][j])
        k+=1
    return k


def compressed():
    count=0
    for rows in product([(1,1),(0,1),(1,0),(0,0)],repeat=4):
        if rank(rows)!=2:
            continue
        bases=[I for I in combinations(range(4),2) if det(*(rows[i] for i in I))]
        weights=[(7,4,4,-3),(2,-1,-3,-7),(-2,-2,-4,-4)]
        def objective(w):
            return max(sum(w[i] for i in I) for I in bases)
        total=tuple(map(sum,zip(*weights)))
        assert objective(total)==sum(map(objective,weights))
        rank_sum=2*total[-1]+sum((total[i]-total[i+1])*rank(rows[:i+1])
                                for i in range(3))
        assert rank_sum==objective(total)
        count+=1
    print("Compressed weight and prefix-rank identities:",count,"full-rank frames.")


def sharing():
    # XY(X+Y) is unchanged up to sign on the puncture permutations.
    for x,y in [(2,3),(3,7),(17,4),(9,25)]:
        orbit=[(x,y),(y,x),(x,-x-y),(-x-y,x),(y,-x-y),(-x-y,y)]
        values=[abs(a*b*(a+b)) for a,b in orbit]
        assert len(set(values))==1
        assert prod(factors(prod(values)))==prod(factors(values[0]))
    # A rectangular matrix of observations. Duplicate rows cost no rank.
    assert [rank([[1,0],[1,0],[1,1]][:i]) for i in (1,2,3)]==[1,1,2]
    print("Six puncture permutations share one radical. Rank increments 1, 0, 1.")


if __name__=="__main__":
    line_turn()
    change_of_winner()
    radicals()
    compressed()
    sharing()


def prescribed():
    # One irrational local root, u^2-2v^2 at 7. Track primitive loss.
    root, modulus = 3, 7
    for depth in range(1, 25):
        a, b, lo, hi = reduce2((modulus, 0), (root, 1))
        assert lo * hi >= modulus**2 and 3 * lo * hi <= 4 * modulus**2
        for x,y in [a,b]:
            assert (x-root*y) % modulus == 0
            g=gcd(x,y)
            assert ((x//g)**2-2*(y//g)**2) % (modulus//gcd(modulus,g)) == 0
        root = next(t for t in range(root,7*modulus,modulus)
                    if (t*t-2) % (7*modulus)==0)
        modulus *= 7
    print("Irrational root at 7: 24 depths, both reduced vectors and primitive losses.")


def atoms():
    for a,b in product(range(-12,13),range(1,13)):
        if gcd(a,b)!=1 or a*b*(a-b)*(a+b)==0:
            continue
        def odd_support(x,y):
            g=gcd(x,y)
            return set(factors(abs(x*y*(x-y))//g**3))-{2}
        assert odd_support(a*a,b*b)==odd_support((a-b)**2,(a+b)**2)
    exponents=(6,10,15)
    total=0
    for k in (1,2,3):
        for block in combinations(exponents,k):
            total+=(-1)**(k+1)*gcd(*block)
            for j in range(1,17):
                assert gcd(*(2**(j*m)-1 for m in block))==2**(j*gcd(*block))-1
    assert total==22
    assert Q(75,8)**2==Q(25,4)**3-25*Q(25,4)
    print("Square covers, elliptic point and power intersections: union degree away from 0 and infinity = 22.")


def crossing():
    def gain(rows,p,a,b):
        data=[(Q(1),Q(0)),(Q(0),Q(1))]+[(Q(x,p**a),Q(y,p**b)) for x,y in rows]
        return max(factors(det(x,y).denominator).get(p,0)
                   for x,y in combinations(data,2))
    for p,a,b in product((2,3,5,7),range(1,7),range(1,7)):
        assert gain([(1,1)],p,a,b)==max(a,b)
        assert gain([(1,1),(1,3)],p,a,b)==a+b-(p==2)
        for rows in [[(1,1),(0,5)],[(1,2),(2,9)]]:
            assert gain(rows,p,a,b)==a+b-(p==5)
    print("Crossing: 576 exact determinant comparisons, including bad primes.")


def projection():
    count=0
    for v in product(range(5),repeat=5):
        feasible=any(all(x<=t for x in v) and sum(t-x for x in v)<=2*t
                     for t in range(5))
        assert feasible==(sum(v)>=3*max(v))
        count+=1
    print("Projection height eliminated on",count,"grid profiles for five rows of rank two.")


if __name__=="__main__":
    prescribed()
    atoms()
    crossing()
    projection()

def half_depth():
    # The smooth quartic x^4+y^4-z^4, chart z=1.
    # Compare the linear test with every normalized lift and radial scalings.
    total=accepted=branches=0
    for p,r in [(3,2),(3,3),(3,4),(5,2),(7,3)]:
        k=(r+1)//2
        q,m=p**k,p**(r-k)
        for a,b in product(range(q),repeat=2):
            f=a**4+b**4-1
            if f%q:
                continue
            branches+=1
            lifts=[]
            for u,v in product(range(m), repeat=2):
                linear=(f//q+4*a**3*u+4*b**3*v)%m==0
                x,y=a+q*u,b+q*v
                assert linear==((x**4+y**4-1)%(q*m)==0)
                total+=1
                if linear:
                    accepted+=1
                    lifts.append((x,y))
            assert len(lifts)==m
            for A,B in [lifts[0],lifts[-1]]:
                for t,u,v in product([0,1,2,p],range(m),range(m)):
                    x,y=t*a+q*u,t*b+q*v
                    row=(4*A**3*x+4*B**3*y-4*t)%(q*m)==0
                    assert row==((t*(f//q)+4*a**3*u+4*b**3*v)%m==0)
                    if row:
                        assert (x**4+y**4-t**4)%(q*m)==0
    print("Half depth:",branches,"branches,",total,"full chart lifts,",accepted,"accepted.")


def contact_orders():
    from math import comb, factorial
    count=0
    for j in range(9):
        # a_i=1, b_i=i+1, c_i=(-1)^i binom(j,i).
        for degree in [2*j+4,2*j+9]:
            coefficients=[0]*(degree+1)
            for i in range(j+1):
                c=(-1)**i*comb(j,i)
                for l in range(degree):
                    coefficients[l+1]+=c*comb(degree-1,l)*(i+1)**l
                coefficients[degree]+=c**degree
            assert not any(coefficients[:j+1])
            assert coefficients[j+1]==(-1)**j*factorial(j)*comb(degree-1,j)
            count+=1
    print("Osculating lines:",count,"exact expansions, orders 1 through 9.")


def branch_reconstruction():
    # At modulus 19 and box radius 3, two projective primitive answers
    # in the same chart class would have minors <19 in absolute value.
    q=19
    classes={}
    for v in product(range(-3,4),repeat=5):
        if v[-1]<=0 or gcd(*v)!=1:
            continue
        key=tuple(x*pow(v[-1],-1,q)%q for x in v[:-1])
        assert key not in classes
        classes[key]=v
    # Just below threshold the vectors (3,2) and (-2,3) collide mod 13.
    assert det((3,2),(-2,3))==13
    print("Half-depth reconstruction:",len(classes),"primitive directions, no collisions mod 19.")


if __name__=="__main__":
    half_depth()
    contact_orders()
    branch_reconstruction()

def third_block():
    # f(x,y) = y-x^4-x^2. At a fixed first block, use exact points
    # on the graph, varying every possible tangent step.
    def g(t):
        return t**4+t**2
    count=0
    for q in (2,3,4,5,7,8,9,11,13):
        for t,a,b in product(range(q),repeat=3):
            defect=g(t+q*a)+g(t+q*b)-g(t)-g(t+q*(a+b))
            assert defect%q**2==0
            assert (defect//q**2+(12*t*t+2)*a*b)%q==0
            count+=1
    print("Third-block Hessian:",count,"corners including powers of two.")


def zero_tables():
    # All 2x2 bilinear forms, including singular and nonsymmetric forms.
    for p in (2,3,5):
        vectors=list(product(range(p),repeat=2))
        classes={}
        for a,b,c,d in product(range(p),repeat=4):
            if not any([a,b,c,d]):
                continue
            table=tuple(((a*x+b*y)*z+(c*x+d*y)*w)%p==0
                        for x,y in vectors for z,w in vectors)
            unit=pow(next(t for t in (a,b,c,d) if t),-1,p)
            norm=tuple(t*unit%p for t in (a,b,c,d))
            assert classes.setdefault(table,norm)==norm
        assert len(classes)==(p**4-1)//(p-1)
    print("Zero tables recover all 2x2 nonzero pairings up to scale over F2, F3 and F5.")


def trace_and_budget():
    # A conjugate pair over Q(sqrt(2)); the trace matrix recovers
    # the rational plane spanned by the two coefficient vectors.
    P=[1,0,2,-1]
    Qv=[0,1,3,4]
    for a,b in product(range(-4,5),repeat=2):
        if not (a or b):
            continue
        cols=[[2*a*(x*z+2*y*w)+4*b*(x*w+y*z)
               for x,y in zip(P,Qv)] for z,w in zip(P,Qv)]
        assert rank(cols)==rank(cols+[P,Qv])==2
    for n in range(2,16):
        for d in range(n+2,n+12):
            for k in range(1,8*d+1):
                assert k-(n+1)*(k//d)>=1
    print("Trace: 80 conjugate pairs of weighted squares. Positive mixed degree cost verified on grid.")


if __name__=="__main__":
    third_block()
    zero_tables()
    trace_and_budget()

def polynomial_gcd(left, right):
    """Rational coefficients, constant term first."""
    def trimmed(a):
        while a and not a[-1]:
            a.pop()
        return a
    a,b = trimmed(list(map(Q,left))),trimmed(list(map(Q,right)))
    while b:
        while len(a)>=len(b):
            ratio,shift=a[-1]/b[-1],len(a)-len(b)
            for i,c in enumerate(b):
                a[shift+i]-=ratio*c
            trimmed(a)
        a,b=b,a
    return [c/a[-1] for c in a]


def primitive_coordinates(coords):
    from math import lcm
    den=lcm(*(v.denominator for v in coords))
    raw=[int(v*den) for v in coords]
    common=gcd(*raw)
    assert common>0
    return tuple(v//common for v in raw)


def quartic_report(t,point):
    U,B=point
    A=t**9-t
    X,V=U/A,B/A
    Y=t**3*X-1
    assert t*X**3-Y**3+(t**3*X-Y)*V**2==0
    report=primitive_coordinates((X+t*V,Y-V,X-t*V,Y+V))
    x,y,z,w=report
    assert x**4+y**4-z**4==w**4
    assert (x-z)==t*(w-y)
    return report


def quartic_table():
    from math import comb
    def possible(u):
        x,y,z=u
        coeff=[comb(4,j)*y**j*(x-z)**(4-j) for j in range(5)]
        coeff[4]-=x**4+y**4-z**4
        return coeff
    total=0
    for t in map(Q,[-4,-3,-2,2,3,4,Q(3,2),Q(5,3)]):
        A=t**9-t
        a,b,c=-3*t**6,3*t**3*A,-A*A
        u=A/(t**3-t)
        seed=(u,u)
        x,y=seed
        points=[]
        for k in range(1,6):
            assert y*y==x**3+a*x*x+b*x+c
            points.append(quartic_report(t,(x,y)))
            m=(3*x*x+2*a*x+b)/(2*y) if k==1 else (y-u)/(x-u)
            xnew=m*m-a-x-u
            x,y=xnew,m*(x-xnew)-y
        for one,two in combinations(points,2):
            g=polynomial_gcd(possible(one[:3]),possible(two[:3]))
            assert g==[-t,1]
            for X,Y,Z,W in (one,two):
                assert Y+(X-Z)/(-g[0])==W
            total+=1
        if t==2:
            assert points[:3]==[(3,1,-1,3),(76,1203,1176,653),
                                (-2061283,1584749,2219449,-555617)]
    print("Quartic:",total,"two-report gcd recoveries over eight fibres, including P+2P.")


def sextic_table():
    def possible(u):
        x,y,z=u
        return [z**3-y**3,2*x**3,y**3+z**3]
    total=0
    for s in map(Q,range(2,11)):
        t=(1-s**3)/(1+s**3)
        a,b,c=2*t,t*t-1,t*t+1
        point=(s,Q(1),s)
        points=[]
        for j in range(4):
            x,y,z=point
            w=x**3+t*(y**3+z**3)
            assert w*w==x**6+y**6-z**6
            U,V,W=a*x**3,b*y**3,c*z**3
            assert U+V+W==0
            points.append(point)
            point=primitive_coordinates((x*(V-W),y*(W-U),z*(U-V)))
            assert a*x*x*point[0]+b*y*y*point[1]+c*z*z*point[2]==0
        for one,two in combinations(points,2):
            assert polynomial_gcd(possible(one),possible(two))==[-t,1]
            total+=1
    print("Sextic:",total,"pair recoveries; 36 exact cubic tangent steps and square identities.")


def relation_ledgers():
    plane=[(d,m) for d in range(4,60) for m in range(2,d+1)
           if d%m==0 and m*(d-3)<=d]
    assert plane==[(4,2),(4,4),(6,2)]
    # Each entry is one prime's vector of valuations on SNC components.
    contacts=[(3,0,4),(1,2,1),(0,0,7),(1,0,0)]
    count=0
    for row in product(range(5),repeat=3):
        for depths in contacts:
            mult=sum(x*y for x,y in zip(row,depths))
            along=sum((x-1)*y for x,y in zip(row,depths) if x)
            repeat=sum(max(y-1,0) for x,y in zip(row,depths) if x)
            overlap=max(sum(bool(x*y) for x,y in zip(row,depths))-1,0)
            assert mult-int(mult>0)==along+repeat+overlap
            count+=1
    print("Root orders:",plane,"and",count,"local decompositions of the lost radical.")


def tangent_plane_orders():
    """Compute leading powers in (93) after a nonlinear chart change.

    With h=T^(-1/3), scale t=a h^2 and r=(b,c) h^6.  Each entry
    has degree at most six. Interpolate every 3-minor exactly.
    """
    def order(values):
        if not any(values):
            return 19
        # Newton interpolation at 0,...,18 in the ordinary monomial basis.
        poly = [Q(0)] * len(values)
        base = [Q(1)]
        for k in range(len(values)):
            for i, u in enumerate(base):
                poly[i] += values[0] * u
            values = [v-u for u,v in zip(values, values[1:])]
            base = [(u-k*v)/(k+1) for u,v in zip([Q(0)]+base,base+[Q(0)])]
        return next(i for i,u in enumerate(poly) if u)

    def minors(h,a,b,c):
        p = (1, a*h**2, a*a*h**4+b*h**6, (a**3+c)*h**6)
        da = (0, h**2, 2*a*h**4, 3*a*a*h**6)
        db = (0, 0, h**6, 0)
        dc = (0, 0, 0, h**6)
        for q,r in combinations((da,db,dc),2):
            for omit in range(4):
                i,j,k = (l for l in range(4) if l!=omit)
                yield (p[i]*(q[j]*r[k]-q[k]*r[j]) -
                       p[j]*(q[i]*r[k]-q[k]*r[i]) +
                       p[k]*(q[i]*r[j]-q[j]*r[i]))

    least = [19]*4
    count = 0
    for a,b,c in product((-1,0,1),repeat=3):
        columns = zip(*(minors(h,a,b,c) for h in range(19)))
        for i,values in enumerate(columns):
            d = order(list(values))
            least[i%4] = min(least[i%4],d)
            count += 1
    assert least == [12,10,8,8]
    powers = [3-Q(v,3) for v in least]
    assert sum(powers) == -Q(2,3)
    assert all(powers[0]+(m-1)*max(powers)<0 for m in (1,2,3))
    print("Curved arc:",count,"tangent minors, orders",least,"and total exponent",sum(powers))


if __name__=="__main__":
    quartic_table()
    sextic_table()
    relation_ledgers()
    tangent_plane_orders()


def half_speed():
    from itertools import permutations
    triples = list(combinations(range(5), 3))

    def wedge(i, j, k):
        if len({i,j,k}) != 3:
            return [0]*10
        sign = (-1)**((i>j)+(i>k)+(j>k))
        return [sign*int(idx == tuple(sorted((i,j,k)))) for idx in triples]

    # Coefficients of p(t) wedge p'(t) wedge e_k for p=(1,t,t^2,t^3,0).
    def layer(order, frame):
        rows = []
        for k in range(5):
            row = [0]*10
            for i, j in combinations(range(4), 2):
                if i+j-1 == order:
                    row = sub(row, wedge(frame[i], frame[j], k), i-j)
            rows.append(row)
        return rows

    flag = []
    for order, target in enumerate([3,5,7]):
        flag.extend(layer(order, range(5)))
        assert rank(flag) == target
    assert all(not row[triples.index(key)] for row in flag
               for key in [(1,3,4),(2,3,4)])
    intersections = []
    for frame in permutations(range(5)):
        if frame[0] in [0,1]:
            continue
        conjugate = layer(0, frame)+layer(1, frame)
        intersections.append(3+5-rank(flag[:5]+conjugate))
    assert set(intersections) == {0,1}
    print("Half-speed flags: dimensions 3, 5, 7 and",len(intersections),
          "secant tests with largest intersection", max(intersections))

    # The second powers through order 3 on two jets over a split field.
    def square_terms(frame):
        return [[int(frame.index(i)+frame.index(j) == degree)
                 for i in range(4) for j in range(i,4)]
                for degree in range(4)]

    ranks = {rank(square_terms(list(range(4)))+square_terms(perm))
             for perm in permutations(range(4)) if perm[0] != 0}
    assert max(ranks) == 8 and 3*4-3 == max(ranks)+1 < 3*5-3
    print("Quadratic readings: 18 paired jet tests, maximum dimension", max(ranks))


if __name__=="__main__":
    half_speed()

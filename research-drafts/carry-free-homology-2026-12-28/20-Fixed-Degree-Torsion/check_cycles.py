"""Three-coordinate certificates on the input side of Paper 20, Theorem 1.2."""
from collections import Counter, defaultdict

assert __debug__


def boundary(t):
    for i, u in enumerate(t):
        v = t[(i+1) % 3]
        yield (min(u, v), max(u, v)), 1 if u < v else -1


def check(m):
    # Triangulate a disk with 3m outer vertices and glue its boundary
    # by winding m times around the cycle [0,1]+[1,2]+[2,0].
    N = 3*m
    center = N+3
    triangles = []
    dual = {}

    def add(t, heights):
        triangles.append(t)
        for (edge, sign), i in zip(boundary(t), range(3)):
            d = (sign*(heights[(i+1) % 3]-heights[i])) % m
            assert dual.setdefault(edge, d) == d

    for i in range(N):
        a, b = i % 3, (i+1) % 3
        x, y = i+3, (i+1) % N+3
        add((a, b, y), (i//3, (i+1)//3, 0))
        add((a, y, x), (i//3, 0, 0))
        add((center, x, y), (0, 0, 0))
    assert len(set(tuple(sorted(t)) for t in triangles)) == 3*N
    image = Counter()
    links = defaultdict(lambda: defaultdict(set))
    for t in triangles:
        assert sum(s*dual[e] for e, s in boundary(t)) % m == 0
        for e, s in boundary(t):
            image[e] += s
            u, v = e
            w, = set(t)-set(e)
            links[w][u].add(v)
            links[w][v].add(u)
    gamma = dict(boundary((0, 1, 2)))
    assert {e: z for e, z in image.items() if z} == {e: m*z for e, z in gamma.items()}
    assert sum(z*dual[e] for e, z in gamma.items()) % m == 1
    for link in links.values():
        todo = [min(link)]
        reached = set()
        while todo:
            v = todo.pop()
            if v not in reached:
                reached.add(v)
                todo.extend(link[v])
        assert reached == set(link)
    print(m, 'triangles', len(triangles), 'support', len(gamma),
          'pairing', 1, 'connected links', len(links))


for order in (2, 3, 4, 5, 6, 12, 25, 101):
    check(order)

"""Exact replays for rank_charts.py. No numerical tolerance or random tests."""
from itertools import combinations, product
from math import gcd

import sympy as sp

from orbit_price import PriceProblem
from rank_charts import Chart, ObservableLattice, evaluate


def all_exponents(d, b):
    return [a for a in product(range(b+1), repeat=d) if sum(a) == b]


def replay(schedule, degree, answer, polynomial=False):
    for denominator, *numerators in schedule.formulas:
        if polynomial:
            assert denominator == {(0,)*len(schedule.lift): 1}
        for p in (denominator, *numerators):
            assert all(min(m) >= 0 and sum(m) <= degree for m in p)
    for j in range(schedule.period, schedule.period+16):
        record = schedule.record(j)
        assert schedule.previous(record) == schedule.record(j-schedule.period)
        assert schedule.decode(j, record) == tuple(answer(j))


def veronese():
    count = 0
    for d in (2, 3, 4):
        for b in range(2, 9 if d == 2 else 5):
            exps = all_exponents(d, b)
            primes = (3, 5, 7, 11)[:d]
            problem = PriceProblem([{a: 1} for a in exps])
            lattice = ObservableLattice(problem)
            assert abs(sp.Matrix(lattice.basis).det()) == b
            for mult in (1, 2, b):
                step = tuple(2**(mult*(sum(a)//b)) * evaluate(primes, a)
                             for a in lattice.basis)
                schedule = lattice.split_schedule(b, step, polynomial=True)
                assert schedule.period == b//gcd(b, mult)

                def expected(j):
                    return [(2**mult*evaluate(primes, a))**j for a in exps]

                replay(schedule, b, expected, polynomial=True)
                count += 1
            if d == 2 or (d == 3 and b <= 3):
                step = tuple(2**(sum(a)//b)*evaluate(primes, a) for a in lattice.basis)
                one = lattice.split_schedule(b, step)
                next_degree = lattice.split_schedule(b+1, step, polynomial=True)
                assert one.period == next_degree.period == 1
                expected = lambda j: [(2*evaluate(primes, a))**j for a in exps]
                replay(one, b, expected)
                replay(next_degree, b+1, expected, polynomial=True)
                count += 2
    print("Veronese schedules", count, "with 16 exact backward steps and decodings each")


def denominators():
    base = PriceProblem([{(2,): 2, (0,): 7}], {(1,): 3, (0,): 1})
    lattice = ObservableLattice(base)
    assert not list(lattice.charts(1))
    assert not list(lattice.charts(5, polynomial=True))
    schedule = lattice.split_schedule(2, (-2,), initial=(sp.Rational(2, 5),))

    def expected(j):
        t = sp.Rational(2, 5)*(-2)**j
        return [(2*t*t+7)/(3*t+1)]
    replay(schedule, 2, expected)
    # An ambient lattice of larger rank, a nonprimitive sublattice and
    # a removable Laurent common factor.
    p = PriceProblem([{(4, 4, -2): 1, (6, 6, -3): -1}],
                     {(0, 0, 0): 1, (2, 2, -1): -1})
    lattice = ObservableLattice(p)
    assert lattice.rank == 1 and abs(lattice.basis[0][0]) == 4
    schedule = lattice.split_schedule(1, lattice.restrict((2, 3, 5)))
    replay(schedule, 1, lambda j: [sp.Rational(6**4, 25)**j])
    for t, shift, expected_period in ((-4, 2, 2), (4, 2, 1), (16, 6, 3),
                                       (sp.Rational(-25, 9), 4, 2)):
        chart = Chart(((shift,),), (0,), shift)
        period, lift = chart.lift_period((t,))
        assert period == expected_period and lift[0]**shift == t**period
    print("Signed lifts, genuine poles, removable factors, initial points and ambient lattices passed")


def enumeration():
    total = 0
    for b in (1, 2, 3):
        for last in ((-1, 1), (0, 2), (1, 1), (2, 3), (3, -1)):
            # This tuple has full support lattice and the standard basis.
            exps = [(0, 0), (1, 0), (0, 1), last]
            task = ObservableLattice(PriceProblem([{a: 1} for a in exps]))
            for polynomial in (True, False):
                found = {c.rows for c in task.charts(b, polynomial=polynomial)}
                allowed = set()
                for u, v in combinations(product(range(-b, b+1), repeat=2), 2):
                    if u[0]*v[1] == u[1]*v[0]:
                        continue
                    images = [(sum(p*q for p, q in zip(u, a)), sum(p*q for p, q in zip(v, a)))
                              for a in exps]
                    # Independently try all allowed translations.
                    for x, y in product(range(1 if polynomial else b+1), repeat=2):
                        if all(i+x >= 0 and j+y >= 0 and i+j+x+y <= b for i, j in images):
                            allowed.add((u, v))
                            break
                assert found == allowed
                total += 1
    print("Exhaustive translated-simplex comparisons", total)


def nonsplit():
    # Actual support for (s+3/s,(t+u/t)/(1+u)), Galois inverts t.
    field = sp.QQ.algebraic_field(sp.sqrt(2))
    u = (3+sp.sqrt(2))/(3-sp.sqrt(2))
    p = PriceProblem([{(1, 0): 1, (-1, 0): 3},
                      {(0, 1): 1/(1+u), (0, -1): u/(1+u)}],
                     field=field, galois_generators=[[[1, 0], [0, -1]]])
    lattice = ObservableLattice(p)
    charts = list(lattice.charts(4))
    assert charts and all(c.rows[0][0] == c.rows[1][0] and
                          c.rows[0][1] == -c.rows[1][1] and c.index % 2 == 0
                          for c in charts)
    assert any(c.rows == ((1, -1), (1, 1)) for c in charts)
    assert all((z*z-2) % 3 for z in range(3))
    # Test the actual switching instructions, using exact quadratic arithmetic.
    U = field.convert(u)
    W = field.convert(3*u)
    one = field.one
    for j in range(2, 62):
        exponent = j//2 if j % 2 == 0 else -(j//2)
        w = W**exponent
        wp = (field.convert(3)/U)**exponent
        prior = W**(exponent + (1 if j % 2 else -1))
        assert prior == (w*W if j % 2 else w/W)
        s, t = field.convert(3**j), U**j
        assert ((w*wp)**2+field.convert(3))/(w*wp) == s+field.convert(3)/s
        assert (w*w+U*wp*wp)/((one+U)*w*wp) == (t+U/t)/(one+U)
    print("Nonsplit switching example", len(charts), "charts and 60 two-instruction steps")


if __name__ == "__main__":
    enumeration()
    denominators()
    nonsplit()
    veronese()
    print("All rank-boundary checks passed.")

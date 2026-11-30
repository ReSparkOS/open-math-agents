"""Independent real-coordinate referee for the raised-strip shoulder.

Run with Python and z3-solver. The last calculation uses only fractions.
First prove which bases actually lie in the sum of two old polygons, then
check the mixed/new rows on a slightly larger candidate than the true tile.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

try:
    import z3
except ImportError:
    sys.path.insert(0, str(Path(__file__).parent / "board-0086-review/lib"))
    import z3


HALF = Q(1, 2)
A, B, c = Q(125, 192), Q(221, 192), Q(61, 48)
L, h, delta = Q(11, 24), Q(25, 96), Q(1, 96)
d, T, D = L - h, B - 1, 2 * (c - B)
tags = ((0, 0), (0, 1), (1, 0))


def check_geometry():
    v, eps = z3.Reals("v eps")
    common = [0 < v, v <= Q(3, 128), 0 < eps, eps < Q(1, 120)]
    totals = {}

    def exclude(name, *requirements):
        solver = z3.Solver()
        solver.add(*common, *requirements)
        status = solver.check()
        assert status == z3.unsat, (name, status, solver.model() if status == z3.sat else "")
        totals[name] = totals.get(name, 0) + 1

    def pair(name):
        return z3.Reals(name + "_x " + name + "_y")

    def old(p):
        x, y = p
        s = x + y
        return z3.And(x > 0, y > 0, x < 1, y < 1, s < c, z3.Or(
            z3.And(x > HALF, A < s, s < B),
            z3.And(x > HALF, y < HALF, B + eps < s),
            z3.And(x < HALF, y > HALF, B + eps < s, Q(3, 2) + eps < s + x)))

    def level(p):
        return L - p[0] - p[1]

    def full(p):
        return z3.And(p[0] > 0, p[1] > 0, level(p) > 0, level(p) < h + v)

    def safe(p):
        return z3.And(full(p), z3.Or(level(p) <= h, p[0] >= T + level(p) - h))

    def corner_free(p):
        return z3.Or(level(p) > delta + v / 2, p[1] > level(p))

    def lift(p, tag):
        return tuple((1 - a + t) / 2 for a, t in zip(p, tag))

    def row(x, y, z):
        i, j = z3.Ints("carry_x carry_y")
        return z3.And(x[0]+z[0] == 2*y[0]+i, x[1]+z[1] == 2*y[1]+j)

    def imin(x, y):
        return z3.If(x <= y, x, y)

    def imax(x, y):
        return z3.If(x >= y, x, y)

    p, q, e, m, f = map(pair, ("p", "q", "e", "m", "f"))
    a, b = m
    r = level(m) - h
    forbidden = z3.And(r > eps, a < T + r - eps)
    # The partners must be lower and upper-left and have zero total carry.
    exclude("sumset forward", full(m), old(p), old(q), row(p, lift(m, (0, 0)), q),
            z3.Not(forbidden))
    # Supply actual partners for EVERY point in the claimed forbidden region.
    ell = imin(r - eps, T + r - eps - a) / 2
    s1, s2 = A + ell, B + r - ell
    w1 = 1 - a
    x2 = (imax(Q(3,2) + eps - s2, w1 - s1) + imin(HALF, w1 - HALF)) / 2
    x1 = w1 - x2
    lower, upper = (x1, s1-x1), (x2, s2-x2)
    exclude("sumset converse with explicit endpoints", full(m), forbidden,
            z3.Not(z3.And(old(lower), old(upper),
                          lower[0]+upper[0] == 1-a, lower[1]+upper[1] == 1-b)))
    for mt in tags:
        y = lift(m, mt)
        exclude("disjoint", old(p), full(m), p[0] == y[0], p[1] == y[1])
        exclude("two old endpoints", old(p),old(q),safe(m),row(p,y,q))
        for et in tags:
            z = lift(e, et)
            cond = (old(p), safe(m), full(e), row(p, y, z))
            en, mn = level(e), level(m)
            if et == (0, 0):
                exclude("zero returns first coordinate", *cond, 2*m[0] >= e[0])
                exclude("low-a zero endpoint sees old roof", *cond, e[0] <= 2*T, mn > h)
                exclude("sloping zero roof", *cond, mn > h, mn-h >= e[0]/2-T)
            else:
                exclude("upper old partner", *cond, sum(p) > B,
                        z3.Or(en <= 2*mn, e[1] >= 2*m[1]))
                exclude("lower old partner", *cond, sum(p) < B,
                        z3.Or(en <= D+2*mn, mn >= delta+v/2))
                exclude("retained lower-return middle", *cond, sum(p)<B, corner_free(m),
                        m[1] <= mn)
            for ft in tags:
                exclude("three new sites", full(e), full(m), full(f), row(z,y,lift(f,ft)),
                        z3.Or(et != ft, e[0]+f[0] != 2*m[0], e[1]+f[1] != 2*m[1]))
    # The low corner cannot contain a potential zero point given a<2d.
    exclude("corner misses zero region",full(m),a<2*d,m[1]<=level(m),level(m)<=delta+v/2)
    # Fixed numbers below give enough slack for every newly included zero point.
    exclude("new shoulder lies in short-a branch",safe(m),r>0,a>=2*T)
    print("continuous counterexample queries, all UNSAT:", totals)


def check_area():
    assert A+B==2*c-1+h and d==Q(19,96) and T==Q(29,192)
    v = Q(1,96)
    shoulder_width = d-T
    assert shoulder_width == Q(3,64) and 2*v<shoulder_width
    # On level h+r, a ranges from T+r to d-r. Three physical sites per base.
    added = 3*(shoulder_width*v-v*v)/4
    extra_corner = ((delta+v/2)**2-delta**2)/4
    # Only a>2T pays for the raised roof in its zero-tag test. Its section
    # can shorten by at most v*(L-a)/(L-a/2), a decreasing function of a.
    quotient = (L-2*T)/(L-T)
    assert quotient == Q(30,59)
    tail_cost = v*(2*d-2*T)*quotient/4
    gain = added-extra_corner-tail_cost
    assert gain == Q(1103,8699904) > Q(12678,10**8)
    print("at v=1/96:", "three-sheet gain", added, "extra corner", extra_corner,
          "zero-tail cost at most", tail_cost, "certified net gain", gain)


def sharper_gain(v, sloping, bins=96):
    """Bracket the exact area difference, integrating a rational weight times a tent."""
    assert 0<v<=(d-T)/2
    points = sorted({2*T, 2*d, 2*T+2*v, 2*d-2*v})

    def tent(a):
        # The old sheet's physical roof is L-a for a>2T>d.
        cap = min(v, d-a/2)
        return min(cap,a/2-T) if sloping else cap

    def weight(a):
        return (L-a)/(L-a/2)

    lower_loss,upper_loss = Q(0),Q(0)
    for start,end in zip(points,points[1:]):
        for i in range(bins):
            l,r = start+(end-start)*Q(i,bins),start+(end-start)*Q(i+1,bins)
            # The tent is affine here; the weight decreases on [l,r].
            tent_area = (r-l)*(tent(l)+tent(r))/2
            lower_loss += tent_area*weight(r)/4
            upper_loss += tent_area*weight(l)/4
    added = 3*((d-T)*v-v*v)/4
    extra_corner = ((delta+v/2)**2-delta**2)/4
    return added-extra_corner-upper_loss,added-extra_corner-lower_loss


if __name__ == "__main__":
    check_geometry()
    check_area()
    # Reference bounds are independently reported for the previous, unextended
    # tile in phase21_mixed_corner_referee.py. The gain bounds above need none.
    for v, sloping, claimed in [(Q(1,96),False,Q('0.2945085')),
                                (Q(1,64),False,Q('0.2945309')),
                                (Q(1,96),True,Q('0.2945218')),
                                (Q(1,53),True,Q('0.2945672'))]:
        lo,hi=sharper_gain(v,sloping)
        low=Q('0.2943438145591940')+lo
        high=Q('0.2943438145591944')+hi
        assert low>claimed
        print("v",v,"sloping roof",sloping,"limiting area between",
              f"{float(low):.10f}", "and", f"{float(high):.10f}",
              "(comparison with displayed threshold uses exact fractions)")

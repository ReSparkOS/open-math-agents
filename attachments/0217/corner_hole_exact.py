"""Exact (rational) check of the hole condition for the upper corner (0215): no two points of the old part, taken from
my own flat-family model at L = 371/639, y = 18/391, sum modulo Z^2 into Tri = {w1 < A+D, w2 < 1, w1+w2 > 1+A+eta}.
The old part is covered by convex polygons, each a SUPERSET of a piece of my model's tile (trims dropped; the zero
sheet's curved lower boundary dropped, the crop X1 > 2497/8520 kept). For every pair of pieces and every shift k in
{0,1}^2, the Minkowski sum (hull of vertex sums) minus k is clipped by Tri in exact arithmetic; a positive area would
be a violation. A control without the crop is run too."""
import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, '../corner'); import corner_check as cc
L = F(371, 639); Y = F(18, 391); T = L - F(1, 2); h = 3 * T; V = 1 - 3 * L / 2; H = h + V
A_ = L; B_ = L + F(1, 2); c_ = (3 - L) / 2; a0 = T - Y; half = F(1, 2)
AC = F(505, 639); D = F(1, 360); ETA = F(1, 10 ** 8); CROP_A = 1 - 2 * F(2497, 8520)     # X1 > 2497/8520  <=>  a < CROP_A
def poly_from(halfplanes, box=((-2, -2), (3, -2), (3, 3), (-2, 3))):
    P = [(F(x), F(y)) for x, y in box]
    for hp in halfplanes:
        P = cc.clip(P, *hp)
        if not P: return []
    return P
# old polygons (physical), supersets of my model's old part
old = [cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_), (2, 1, Y + half + A_)]),
       cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
       cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])]
# base strip in (a, n): 0 < a < 1/2, n > 0, n < L - a, n < H, and (n < h  or  n < h + a - a0)
def strip(extra):
    base = [(1, 0, 0), (-1, 0, -half), (0, 1, 0), (-1, -1, -L), (0, -1, -H)] + extra
    return [poly_from(base + [(0, -1, -h)]), poly_from(base + [(1, -1, h - a0)])]
def to_phys(P, t):           # (a, n) -> X = ((1 - a + t1)/2, (1 - b + t2)/2), b = L - a - n
    return [((1 - a + t[0]) / 2, (1 - (L - a - n) + t[1]) / 2) for a, n in P]
def pieces(crop=True):
    out = [('old%d' % i, P) for i, P in enumerate(old) if P]
    for t in ((1, 0), (0, 1)):
        for j, P in enumerate(strip([])):
            if P: out.append(('odd%s.%d' % (t, j), to_phys(P, t)))
    for j, P in enumerate(strip([(-1, 0, -CROP_A)] if crop else [])):
        if P: out.append(('zero.%d' % j, to_phys(P, (0, 0))))
    return out
def hull(pts):
    pts = sorted(set(pts))
    def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]
tri = [(-1, 0, -(AC + D)), (0, -1, -1), (1, 1, 1 + AC + ETA)]      # keep w1 <= A+D, w2 <= 1, w1+w2 >= 1+A+eta (closure)
for crop in (True, False):
    ps = pieces(crop); bad = []
    for (n1, P1), (n2, P2) in itertools.combinations_with_replacement(ps, 2):
        Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
        for k in itertools.product((0, 1, 2), repeat=2):
            R = [(x - k[0], y - k[1]) for x, y in Q]
            for hp in tri:
                R = cc.clip(R, *hp)
                if not R: break
            if R and cc.area(R) > 0: bad.append((n1, n2, k, float(cc.area(R))))
    print('%s: %d pieces, %d pairs; pairs whose sum meets Tri in positive area: %d %s' %
          ('crop X1 > 2497/8520' if crop else 'NO crop (control)', len(ps), len(ps) * (len(ps) + 1) // 2, len(bad), bad[:6]))
print('identity check: A = 1 - (L - H)?', AC == 1 - (L - H), '; crop edge 1/2 + 2497/8520 = A + D?', half + F(2497, 8520) == AC + D)

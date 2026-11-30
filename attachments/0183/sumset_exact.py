"""Exact (rational) check that the new base region lies in the hole of the old sumset P+P (mod Z^2), for the three-support
tile and the lower-corner trade. Old part at zero trim, as a union of convex pieces; P+P = union of Minkowski sums of pieces
(convex hull of vertex sums). For every sum Q, translate k in {0,1}^2 and convex piece of the base region (strip, and the
three shoulder half-plane pieces), the intersection must have zero area.  usage: sumset_exact.py {baseline|trade|shift_only}"""
import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, '../corner'); sys.path.insert(0, '../three'); sys.path.insert(0, '../slant')
import corner_check as cc
import three_check as tc
mode = sys.argv[1]
TRI = mode.startswith('tri')
A, B, c, L, h, H = tc.A_, tc.B_, tc.c_, tc.L_, tc.h_, tc.H_
half = F(1, 2); GM = min(g for b, g in tc.SL)
V = F(33, 1024) if TRI else F(1, 64); U = V * GM
shift = U if mode in ('trade', 'shift_only', 'tri', 'tri_shift_only') else F(0)
SL = [(b - shift, g) for b, g in tc.SL]
cut_corner = (mode == 'trade')
tri_cut = (mode == 'tri')
def walls():
    for al, be in tc.TL:                       # tau_i(s) = (alpha_i + 2 beta_i (c - s)) / 98
        yield al, be
pieces = []
if cut_corner:
    pieces += [cc.region([(1, 0, half + U), (1, 1, A), (-1, -1, -B)]), cc.region([(1, 0, half), (1, 1, A + V), (-1, -1, -B)])]
elif tri_cut:   # keep x1 - 1/2 + GM (s - A) > U  <=>  (1+GM) x1 + GM x2 > U + 1/2 + GM A
    pieces += [cc.region([(1, 0, half), (1, 1, A), (-1, -1, -B), (1 + GM, GM, U + half + GM * A)])]
else:
    pieces += [cc.region([(1, 0, half), (1, 1, A), (-1, -1, -B)])]
for al, be in walls():
    k2 = 2 * be / 98; k0 = (al + 2 * be * c) / 98
    pieces.append(cc.region([(1, 0, half), (k2, -(1 - k2), -half + k0), (1, 1, B), (-1, -1, -c)]))
lf = [(-1, 0, -half), (0, 1, half), (1, 1, B), (-1, -1, -c)]
for al, be in walls():
    k2 = 2 * be / 98; k0 = (al + 2 * be * c) / 98
    lf.append((2 - k2, 1 - k2, F(3, 2) - k0))
pieces.append(cc.region(lf))
pieces = [p for p in pieces if p and cc.area(p) > 0]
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
sums = [hull([(x[0] + y[0], x[1] + y[1]) for x in P1 for y in P2]) for P1, P2 in itertools.combinations_with_replacement(pieces, 2)]
n0 = 2 * c - 1                                  # n = w1 + w2 - n0
base_common = [(1, 0, half), (-1, 0, -1), (0, -1, -1)]
regions = {'strip': base_common + [(1, 1, n0), (-1, -1, -(n0 + h))]}
for i, (b, g) in enumerate(SL):
    regions['shoulder%d' % i] = base_common + [(1, 1, n0 + h), (-1, -1, -(n0 + H)), (-(1 + g), -g, b - 1 - g * (n0 + h))]
bad = []; total = F(0)
for qi, Q in enumerate(sums):
    for k in itertools.product((0, 1), repeat=2):
        Qk = [(x - k[0], y - k[1]) for x, y in Q]
        for name, hp in regions.items():
            poly = Qk
            for a_, b_, k_ in hp:
                poly = cc.clip(poly, a_, b_, k_)
                if not poly: break
            if poly:
                ar = cc.area(poly)
                if ar > 0: bad.append((qi, k, name, float(ar))); total += ar
print('mode %s: %d old pieces, %d Minkowski sums; overlapping (sum, k, region) cases: %d; total overlap area %s = %.3e'
      % (mode, len(pieces), len(sums), len(bad), total, float(total)))
for b_ in sorted(bad, key=lambda t: -t[3])[:6]: print('  ', b_)

"""Hole map of the flat-corner old sumset (zero trim): bases w with w+k outside every Minkowski sum of old pieces, k in {0,1}^2.
Reports hole area by region in (a, n) coordinates and the part of the hole NOT used by the base region R (0<a<1/2, 0<n<U(a))."""
import sys, itertools
import numpy as np
sys.path.insert(0, '../corner')
import flat_check as fc
from fractions import Fraction as F
npc, ns, bad, tot = None, None, None, None
half = F(1, 2)
import corner_check as cc
A_, B_, c_, dl_, L_ = fc.A_, fc.B_, fc.c_, fc.dl_, fc.L_
pieces = [cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_), (2, 1, dl_ + half + A_)]),
          cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
          cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])]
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
sums = [hull([(float(x[0] + y[0]), float(x[1] + y[1])) for x in P1 for y in P2]) for P1, P2 in itertools.combinations_with_replacement(pieces, 2)]
M = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
g = (np.arange(M) + .5) / M; W1, W2 = np.meshgrid(g, g, indexing='ij')
covered = np.zeros(W1.shape, bool)
for Q in sums:
    Q = np.array(Q); nQ = len(Q)
    for k1, k2 in itertools.product((0, 1), repeat=2):
        X = W1 + k1; Y = W2 + k2; inside = np.ones(W1.shape, bool)
        for i in range(nQ):
            x0, y0 = Q[i]; x1, y1 = Q[(i + 1) % nQ]
            inside &= ((x1 - x0) * (Y - y0) - (y1 - y0) * (X - x0)) > 1e-12      # strictly left of each CCW edge
        covered |= inside
hole = ~covered
a = 1 - W1; n = W1 + W2 - float(2 * c_ - 1); b = 1 - W2
Lf = float(L_); a0 = 1 / 12 - float(dl_)
U = np.select([a < a0, a < a0 + .125, a < 5 / 24], [np.full(a.shape, .25), .25 + a - a0, np.full(a.shape, .375)], Lf - a)
inR = (a > 0) & (a < .5) & (n > 0) & (n < U)
cell = 1.0 / M ** 2
print('grid %d: hole area %.5f ; base region R area %.5f ; R inside hole: %.5f (R outside hole %.2e)' % (M, hole.sum() * cell, inR.sum() * cell, (inR & hole).sum() * cell, (inR & ~hole).sum() * cell))
unused = hole & ~inR
print('hole NOT used by R: %.5f' % (unused.sum() * cell))
for name, msk in (('a<1/2, n<0 (below strip)', (a < .5) & (n <= 0)), ('a<1/2, n>=U (above roof)', (a > 0) & (a < .5) & (n >= U) & (b > 0)),
                  ('a>=1/2 (beyond cap)', (a >= .5) & (n > 0)), ('a<0 or b<=0 (other)', (a <= 0) | (b <= 0))):
    print('   unused hole in %-26s: %.5f' % (name, (unused & msk).sum() * cell))
np.save('flat_hole_%d.npy' % M, hole)
# a coarse profile of the unused hole above the roof: for a-bins, max n of hole points above the roof
sel = unused & (a > 0) & (a < .5) & (n >= U) & (b > 0)
for lo in np.arange(0, .5, .05):
    m = sel & (a >= lo) & (a < lo + .05)
    if m.any(): print('   a in [%.2f,%.2f): unused hole above roof area %.5f, n range %.3f..%.3f' % (lo, lo + .05, m.sum() * cell, n[m].min(), n[m].max()))

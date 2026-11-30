"""Exact-geometry hole map of the old sumset P+P (mod 1) for the 0148/0152 old part (A=125/192, B=221/192, cut c).
P+P is a union of Minkowski sums of the three convex old polygons; a base w is in the hole if w + k lies in no sum
for k in {0,1}^2. Reported in base coordinates (a, n) with a = 1-w1, b = 1-w2, n = L-a-b.
usage: python3 hole_map.py [grid side] [cut numerator over 48]"""
import sys, math
from fractions import Fraction as F
import numpy as np
from scipy import ndimage
sys.path.insert(0, '../corner')
import corner_check as cc

A, B = F(125, 192), F(221, 192)
c = F(int(sys.argv[2]), 48) if len(sys.argv) > 2 else F(61, 48)
L = 3 - 2 * c; h = F(25, 96); T = B - 1; v = F(1, 96)
half = F(1, 2)
pieces = {'low': cc.region([(1, 0, half), (1, 1, A), (-1, -1, -B)]),
          'right': cc.region([(1, 0, half), (0, -1, -half), (1, 1, B), (-1, -1, -c)]),
          'left': cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B), (-1, -1, -c), (2, 1, F(3, 2))])}

def hull(pts):
    pts = sorted(set(pts))
    def cross(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

names = list(pieces)
sums = {}
for i, x in enumerate(names):
    for y in names[i:]:
        sums[(x, y)] = hull([(p[0] + q[0], p[1] + q[1]) for p in pieces[x] for q in pieces[y]])

def inside(poly, X, Y):
    """strict interior of a counter-clockwise convex polygon"""
    ok = np.ones(X.shape, bool)
    for i in range(len(poly)):
        (x1, y1), (x2, y2) = poly[i], poly[(i + 1) % len(poly)]
        ok &= (float(x2 - x1) * (Y - float(y1)) - float(y2 - y1) * (X - float(x1))) > 0
    return ok

m = int(sys.argv[1]) if len(sys.argv) > 1 else 1600
g = (np.arange(m) + 0.5) / m
W1, W2 = np.meshgrid(g, g, indexing='ij')
covered = np.zeros(W1.shape, bool); who = {}
for key, poly in sums.items():
    cov = np.zeros(W1.shape, bool)
    for k1 in (0, 1):
        for k2 in (0, 1):
            cov |= inside(poly, W1 + k1, W2 + k2)
    who[key] = cov; covered |= cov
hole = ~covered
a = 1 - W1; b = 1 - W2; n = float(L) - a - b
cell = 1.0 / m ** 2
strip = (n > 0) & (n < float(h)); shoulder = (n >= float(h)) & (n < float(h + v)) & (a >= float(T) + n - float(h)) & (b > 0)
print('cut c = %s, L = %s; hole area %.6f; strip %.6f (exact %.6f); hole inside strip %.6f' %
      (c, L, hole.mean(), strip.mean(), float((L**2 - (L - h)**2) / 2), (hole & strip).mean()))
print('hole inside the 0152 shoulder %.7f (shoulder area %.7f, exact 7/18432 = %.7f)' %
      ((hole & shoulder).mean(), shoulder.mean(), 7 / 18432))
extra = hole & ~strip & ~shoulder
lab, k = ndimage.label(extra)
sizes = ndimage.sum(extra, lab, range(1, k + 1)) * cell
order = np.argsort(-sizes)
print('hole outside strip and shoulder: area %.6f in %d components; largest:' % (extra.mean(), k))
for idx in order[:8]:
    comp = lab == idx + 1
    if sizes[idx] < 5 * cell: break
    print('   area %.6f  a in [%.4f, %.4f]  n in [%.4f, %.4f]  b in [%.4f, %.4f]' % (
        sizes[idx], a[comp].min(), a[comp].max(), n[comp].min(), n[comp].max(), b[comp].min(), b[comp].max()))
# roof: for each a, the largest n reachable in the hole connected to the strip
lab2, _ = ndimage.label(hole)
sid = np.bincount(lab2[strip & hole]).argmax()
mainc = lab2 == sid
abins = np.linspace(0, float(L), 23)
print('roof of the hole component containing the strip (max n per a-bin; h = %.5f, h+v = %.5f):' % (float(h), float(h + v)))
for lo_, hi_ in zip(abins[:-1], abins[1:]):
    sel = mainc & (a >= lo_) & (a < hi_)
    if sel.any(): print('   a in [%.3f,%.3f): max n %.5f' % (lo_, hi_, n[sel].max()))
np.save('hole_%d.npy' % m, hole)

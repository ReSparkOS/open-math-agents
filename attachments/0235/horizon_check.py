"""Independent check of the tilted-seam wedge (0227), from its statement and my own model of the notched tile
(L = 153/265, delta = 35/702, h = 1/365, D = 9/848, eps = 1e-12; corrected exact covers).
Old part: old polygons with the extra cut y > (x - 129/200)/25 (only old0 reaches it), one-bit sheets (tag-01
notched), zero sheet (cropped), plus the existing top patch (reported separately).  New: base wedge
W = {X > 1/2, 2X + Y < 2b, eta < Y < t(1 + X - 2c)}, b = 79/100, c = 129/200, t = 1/25, eta = 1e-8; lifts
((X+i)/2, (Y+j)/2) with tags 00, 11 on all of W and 01 where X > 29/50.
(1) areas (exact): cut cost, new lifts; (2) exact hole test: lower+lower sums vs W (with controls); (3) sampled mixed
returns p + e = 2m (p old, e, m new): Y(e) >= 2 Y(m)."""
import sys, itertools
from fractions import Fraction as F
import numpy as np
sys.argv = ['notch_check_eps2.py', '11/19', '149981/1900000', '7481/190000', '21/380']
exec(open('notch_check_eps2.py').read().split('# areas')[0])
bW = F(62995820000019, 76000000000000); cW = F(191, 300); tW = F(13, 50); ETAw = F(1, 10 ** 8)
CUT = (-tW, 1, -tW * cW)                 # keep y - t x >= -t c  <=>  y >= t (x - c)
Wh = [(1, 0, half), (-2, -1, -2 * bW), (0, 1, ETAw), (1, -1 / tW, 2 * cW - 1)]   # Y < t(1 + X - 2c) <=> X - Y/t > 2c - 1
Wh = [(F(a), F(b), F(k)) for a, b, k in Wh]
Wp = poly_from(Wh); W01 = poly_from(Wh + [(F(741, 1000), 1, F(741, 1000) * (2 * bW - 1))])      # tag 01 only where Y > (741/1000)(2b - 1 - X)
newA = (2 * cc.area(Wp) + cc.area(W01)) / 4
old_cut = [cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_), (2, 1, Y + half + A_), CUT]),
           cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_), CUT]),
           cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2)), CUT])]
cut_cost = sum(cc.area(P) for P in old if P) - sum(cc.area(P) for P in old_cut if P)
print('W vertices %s' % [(round(float(x), 5), round(float(y), 6)) for x, y in Wp])
print('W area %.6e, W(X>29/50) %.6e ; new area (2 W + W01)/4 = %.9e ; cut cost (old polygons) %.9e ; net %.9e' %
      (float(cc.area(Wp)), float(cc.area(W01)), float(newA), float(cut_cost), float(newA - cut_cost)))
print('NET of the seam layer = %.12e (add to my first-layer area; stated final floor 0.298854860472607)' % float(newA - cut_cost))
# exact hole test
patchQ = poly_from(shape)
patch_lifts = [('patch%s' % (k,), [((x + k[0]) / 2, (y + k[1]) / 2) for x, y in patchQ]) for k in ((0, 0), (0, 1), (1, 0))]
def pieces(cut=True):
    out = [('old%d' % i, P) for i, P in enumerate(old_cut if cut else old) if P]
    for t in ((1, 0), (0, 1)):
        for j, P in enumerate(strip(NOTCH_BASE if t == (0, 1) else [])):
            if P: out.append(('odd%d%d.%d' % (t[0], t[1], j), to_phys(P, t)))
    return out
Z = zero_slices(300, True)
def hitsW(P1s, P2s):
    bad = []
    for (n1, P1) in P1s:
        for (n2, P2) in P2s:
            Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
            for k in itertools.product((0, 1, 2), repeat=2):
                R = [(x - k[0], y - k[1]) for x, y in Q]
                for hp in Wh:
                    R = cc.clip(R, *hp)
                    if not R: break
                if R and cc.area(R) > 0: bad.append((n1.split('[')[0], n2.split('[')[0], k, float(cc.area(R))))
    return bad
for cut in (True, False):
    Pc = pieces(cut)
    res = {'polys+polys': hitsW(Pc, Pc), 'polys+zero': hitsW(Pc, Z), 'zero+zero': hitsW(Z[::10], Z), 'patch+lower': hitsW(patch_lifts, Pc + Z), 'patch+patch': hitsW(patch_lifts, patch_lifts)}
    print('%s: %s' % ('with sloped cut' if cut else 'NO sloped cut (control)', {k: len(v) for k, v in res.items()}), [v[:2] for v in res.values() if v][:3], flush=True)

"""Independent check of the capped corner (0216, commit ecc9e5b89a), from its statement and my own flat-family model:
old part = my ridge tile with the zero sheet cut to X1 > 371/1278 + 1/220; new part = lifts (w + (i,j))/2,
(i,j) in {(0,0),(0,1),(1,0)}, of Shape = {eta < v < s < 1/220, s + v < 2869/500000}, s = w1 - A, v = w1 + w2 - 1 - A.
(1) exact shape area and the crop charge (my model); (2) exact hole test (rational clipping of Minkowski sums of
convex outer covers, zero sheet in rigorous slices) with an uncropped control; (3) sampled mixed returns v(e) >= 2v(m)."""
import sys, itertools
from fractions import Fraction as F
from mpmath import mp, mpf, quad, sqrt, log
exec(open('corner_hole_exact.py').read().split('tri = [')[0])            # pieces, strip, to_phys, hull, cc, constants
AC = F(505, 639); DD = F(1, 220); KK = F(2869, 500000); ETA = F(1, 10 ** 8)
CROPX = F(371, 1278) + DD; CROP_A = 1 - 2 * CROPX
shape = [(1, 1, 1 + AC + ETA), (0, -1, -1), (-1, 0, -(AC + DD)), (-2, -1, -(1 + 2 * AC + KK))]
# (1) area
S = [(F(0), F(0))]; S = None
W = [(AC + ETA - 1, F(1, 10)), (AC + F(1, 10), F(1, 10)), (AC + F(1, 10), F(11, 10)), (AC + ETA - 1, F(11, 10))]
P = [(F(-2), F(-2)), (F(3), F(-2)), (F(3), F(3)), (F(-2), F(3))]
for hp in shape: P = cc.clip(P, *hp)
shape_area = cc.area(P); print('shape vertices (w):', [(float(x), float(y)) for x, y in P])
print('shape area %s ; three lifts x 1/4 = %s = %.16e ; stated 54595441140363/9680000000000000000: %s' %
      (shape_area, 3 * shape_area / 4, float(3 * shape_area / 4), 3 * shape_area / 4 == F(54595441140363, 9680000000000000000)))
mp.dps = 30
Lm = mpf(371) / 639; Ym = mpf(18) / 391; Tm = Lm - mpf(1) / 2; hm = 3 * Tm; Vm = 1 - 3 * Lm / 2; Hm = hm + Vm; a0m = Tm - Ym
Cm = Lm - mpf(10) ** -12; em = mpf(10) ** -12
Um = lambda a: min(Lm - a, Hm, max(hm, hm + a - a0m))
th = lambda a: max(mpf(0), Um(a) - (1 + em) * Um(a / 2) * (Cm - a) / (Cm - a / 2))
ca = mpf(CROP_A.numerator) / CROP_A.denominator
bps = sorted(set([ca, mpf(1) / 2, 2 * a0m, Lm - Hm, 2 * (Lm - Hm), Hm - hm + a0m, 2 * (Hm - hm + a0m), a0m, Lm - hm]))
pts = [ca] + [b for b in bps if ca < b < mpf(1) / 2] + [mpf(1) / 2]
charge = sum(quad(th, [pts[i], pts[i + 1]]) for i in range(len(pts) - 1)) / 4
new_lim = mpf('0.297134905396') - charge + mpf(float(3 * shape_area / 4))
print('crop charge (my model, zero sheet with X1 <= 371/1278+1/220): %.6e ; model limit area of the capped tile %.12f -> coefficient %.12f'
      % (charge, new_lim, 2 * sqrt(log(1 / new_lim, 2))))
# (2) exact hole test
C_ = L - F(1, 10 ** 12)
def U(a): return min(L - a, H, max(h, h + a - a0))
def zero_slices(nsl, crop):
    top = CROP_A if crop else half; out = []
    for i in range(nsl):
        lo, hi = top * i / nsl, top * (i + 1) / nsl
        cands = [lo, hi] + [x for x in (2 * a0, 2 * (L - H), 2 * (H - h + a0)) if lo < x < hi]
        m = min(U(x / 2) for x in cands) * (C_ - hi) / (C_ - hi / 2)
        for j, Pp in enumerate(strip([(1, 0, lo), (-1, 0, -hi), (0, 1, m)])):
            if Pp: out.append(('zero[%d].%d' % (i, j), to_phys(Pp, (0, 0))))
    return out
def hits(P1s, P2s):
    bad = []
    for (n1, P1) in P1s:
        for (n2, P2) in P2s:
            Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
            for k in itertools.product((0, 1, 2), repeat=2):
                R = [(x - k[0], y - k[1]) for x, y in Q]
                for hp in shape:
                    R = cc.clip(R, *hp)
                    if not R: break
                if R and cc.area(R) > 0: bad.append((n1, n2, k, float(cc.area(R))))
    return bad
olds = [('old%d' % i, Pp) for i, Pp in enumerate(old) if Pp]
odds = [('odd%s.%d' % (t, j), to_phys(Pp, t)) for t in ((1, 0), (0, 1)) for j, Pp in enumerate(strip([])) if Pp]
for crop in (True, False):
    Z = zero_slices(1000, crop)
    print('%s: old+old %d, old+odd %d, odd+odd %d, old+zero %d, odd+zero %d, zero+zero %d' % ('crop' if crop else 'NO crop (control)',
          len(hits(olds, olds)), len(hits(olds, odds)), len(hits(odds, odds)), len(hits(olds, Z)), len(hits(odds, Z)),
          len(hits([('zeroSuperset', to_phys(Pp, (0, 0))) for Pp in strip([(-1, 0, -CROP_A)] if crop else [])], [('zeroSuperset', to_phys(Pp, (0, 0))) for Pp in strip([(-1, 0, -CROP_A)] if crop else [])]))), flush=True)

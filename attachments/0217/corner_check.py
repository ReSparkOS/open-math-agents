"""Independent numerical check of the upper-corner construction (0215, commit ad1026d6), written from its statement and
my own flat-family model (flatL_check.classify at L = 371/639, y = 18/391, trim 1e-12):
  old part T' = my ridge tile with the zero sheet cut to X1 > 2497/8520 (the crop; sector c0 dropped);
  new part    = lifts (w + (i,j))/2, (i,j) in {(0,0),(0,1),(1,0)}, of Tri = {w1 < A+D, w2 < 1, w1+w2 > 1+A+eta}.
(1) area; (2) hole: no x, z in T' with x + z = w mod 1 for w in Tri (grid sumset, dilated, with an uncropped control);
(3) mixed returns p + e = 2m (p old, e, m new): v(e) >= 2 v(m), v(w) = w1 + w2 - 1 - A (sampled)."""
import sys, math
import numpy as np
from fractions import Fraction as F
sys.argv = ['flatL_check.py', '371/639', '18/391', 'none']
exec(open('flatL_check.py').read().split("if mode ==")[0].replace('E = 1e-7; XI = 2 * E', 'E = 1e-12; XI = 2 * E'))
A = 505 / 639; D = 1 / 360; ETA = 1e-8; CROP = 2497 / 8520
def tile(X1, X2, crop=True):
    old, new, t1, t2, *_ = classify(X1 % 1.0, X2 % 1.0)
    if crop:
        zero = new & (t1 == 0) & (t2 == 0)
        new = new & ~(zero & ((X1 % 1.0) <= CROP))
    return old | new
def in_tri(w1, w2): return (w1 < A + D) & (w2 < 1) & (w1 + w2 > 1 + A + ETA)
v = lambda w1, w2: w1 + w2 - 1 - A
# (1) area: certified pieces vs the corner formula
tri_area = (D - ETA) ** 2 / 2
print('corner: 3 lifts x (1/4) x base triangle (D-eta)^2/2 = %.6e ; formula 3(D-eta)^2/8 = %.6e' % (3 * tri_area / 4, 3 * (D - ETA) ** 2 / 8))
# (2) hole test on a grid, for both the cropped and the uncropped old part
for crop in (True, False):
    q = 4096; c = (np.arange(q) + 0.5) / q
    X1, X2 = np.meshgrid(c, c, indexing='ij'); M = tile(X1, X2, crop)
    Md = M | np.roll(M, 1, 0) | np.roll(M, -1, 0) | np.roll(M, 1, 1) | np.roll(M, -1, 1)          # one-cell dilation
    Md = Md | np.roll(Md, 1, 0) & False
    # grid cells of the (dilated) triangle: w-cells whose square meets Tri
    ws = [(i, j) for i in range(int((A - 2 / q) * q), int((A + D + 2 / q) * q) + 2) for j in range(int((1 - D - 3 / q) * q), q)
          if in_tri(np.array([(i + s) / q for s in (0, 1, 0, 1)]), np.array([(j + s) / q for s in (0, 0, 1, 1)])).any()
          or in_tri(np.array([(i + .5) / q]), np.array([(j + .5) / q])).any()]
    hits = 0; worst = None
    for (i, j) in ws:          # cell centres sum: (a + .5) + (b + .5) = i + 1 -> pair cells a + b = i - 1 + 0/1/2 (cover)
        for di in (-1, 0, 1):
            for dj in (-1, 0, 1):
                sh = np.roll(np.roll(Md[::-1, ::-1], i + di, 0), j + dj, 1)   # Md[(i+di) - a, (j+dj) - b]
                n = int(np.count_nonzero(Md & sh))
                if n: hits += 1; worst = (i, j, di, dj, n)
    print('%s: %d triangle cells (q=%d), sum-hits of the dilated old part: %d %s' % ('cropped' if crop else 'UNCROPPED control', len(ws), q, hits, worst or ''))
# (3) mixed returns into the corner
rng = np.random.default_rng(5); k = 4_000_000
def sample_tri(k):
    out1 = []; out2 = []
    while sum(len(a) for a in out1) < k:
        a = rng.uniform(A + ETA - 1e-9, A + D, 2 * k); b = rng.uniform(1 - D, 1, 2 * k); ok = in_tri(a, b); out1.append(a[ok]); out2.append(b[ok])
    return np.concatenate(out1)[:k], np.concatenate(out2)[:k]
viol = 0; tested = 0; minratio = np.inf
for (i, j) in ((0, 0), (0, 1), (1, 0)):
    for (i2, j2) in ((0, 0), (0, 1), (1, 0)):
        wm1, wm2 = sample_tri(k); we1, we2 = sample_tri(k)
        m1, m2 = (wm1 + i2) / 2, (wm2 + j2) / 2; e1, e2 = (we1 + i) / 2, (we2 + j) / 2
        p1, p2 = (2 * m1 - e1) % 1.0, (2 * m2 - e2) % 1.0
        inT = tile(p1, p2, True); tested += int(inT.sum())
        if inT.any():
            r = v(we1[inT], we2[inT]) / v(wm1[inT], wm2[inT]); minratio = min(minratio, float(r.min())); viol += int((r < 2).sum())
print('mixed returns p + e = 2m with p in the old part: %d sampled rows, v(e)/v(m) min %s, violations of v(e) >= 2 v(m): %d' % (tested, minratio if tested else '-', viol))

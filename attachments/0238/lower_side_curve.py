"""Below the horizontal seam: which LOWER-tier pairs cover each w (Y < 0 side, w2 in (0.85, 1)), and the regions that
a deletion from a single piece would free.  For piece P: region R_P = {w in box : every covering pair contains P};
cost(P) = area(P ∩ (R_P - Q)) over the partners Q; gain bound for lifts on R_P with k tags: k/4 * area(R_P)."""
import sys, numpy as np
n = int(sys.argv[1]); box = [float(v) for v in sys.argv[2:6]]
exec(open('gate_rows.py').read().split("rng = np.random.default_rng(11)")[0])
c = (np.arange(n) + .5) / n
X1, X2 = np.meshgrid(c, c, indexing='ij')
old, new, t1, t2, *_ = classify(X1, X2)
s = X1 + X2; cut = X2 > t_ * (X1 - c_)
P = {'old0': old & (X1 > .5) & (s > Af) & (s < Bf) & cut, 'old1': old & (X1 > .5) & (s > Bf) & (X2 < .5), 'old2': old & (X1 < .5) & (X2 > .5),
     'zero': new & (t1 == 0) & (t2 == 0) & ~(X1 <= CROPX), 'odd10': new & (t1 == 1) & (t2 == 0),
     'odd01': new & (t1 == 0) & (t2 == 1) & ~(2 * X1 + X2 < 7 / 4 - Lq / 2 + EP / 2 + HN), 'patch': in_patch(X1, X2)}
F = lambda A: np.fft.rfft2(A.astype(float)); IF = lambda Z: np.fft.irfft2(Z, s=(n, n))
wv = (np.arange(n) + 1) / n
W1, W2 = np.meshgrid(wv, wv, indexing='ij')
B = (W1 >= box[0]) & (W1 <= box[1]) & (W2 >= box[2]) & (W2 <= box[3])
names = list(P); pairs = [(a, b) for i, a in enumerate(names) for b in names[i:]]
cov = {pq: (IF(F(P[pq[0]]) * F(P[pq[1]])) > .5) & B for pq in pairs}
ncov = sum(v.astype(int) for v in cov.values())
print('box %s: area %.5f ; uncovered by lower pairs %.6f ; covered by exactly 1 pair %.5f, 2 pairs %.5f, >=3 pairs %.5f' % (
    box, B.mean(), (B & (ncov == 0)).mean(), (B & (ncov == 1)).mean(), (B & (ncov == 2)).mean(), (B & (ncov >= 3)).mean()))
flip = lambda A: A[::-1, ::-1]
from scipy import ndimage
Lall = np.zeros((n, n), bool)
for v in P.values(): Lall |= v
dL = ndimage.distance_transform_edt(np.tile(Lall, (3, 3)))[n:2 * n, n:2 * n]
DL = np.full((n, n), -1.0)
for r in (0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32):
    DL[IF(F(dL > r) * F(dL > r)) > .5] = r
for p in names:
  for dmax in (2, 4, 8, 16, 1e9):
    R = B & (ncov > 0) & (DL < dmax)
    for pq, v in cov.items():
        if p not in pq: R &= ~v                     # w must not be covered by any pair avoiding p
    if not R.any(): continue
    if p not in ('old0', 'patch', 'old2', 'odd01', 'zero'): continue
    # deleting from p every x with x + q in R for some partner q (p itself if the pair is (p, p))
    kill = np.zeros((n, n), bool)
    for pq, v in cov.items():
        if p in pq and (v & R).any():
            q = pq[1] if pq[0] == p else pq[0]
            kill |= IF(F(R) * F(flip(P[q]))) > .5
    cost = (P[p] & kill).mean()
    idx = np.argwhere(R); w = (idx + 1) / n
    print('  depth<%-5g freed by deleting from %-6s only: region %.6f (w1 %.3f-%.3f, w2 %.3f-%.3f); cost %.6f; gain bound 3/4 x region = %.6f' % (
        dmax, p, R.mean(), w[:, 0].min(), w[:, 0].max(), w[:, 1].min(), w[:, 1].max(), cost, .75 * R.mean()))

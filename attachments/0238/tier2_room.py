"""Room for the seam tier: the hole of the LOWER tiers (block after the cut, plus the first patch), compared with the
seam base region W actually used.  Hole_L = T^2 minus (L + L); unused = Hole_L minus W.  Grid n x n."""
import sys, numpy as np
from scipy import ndimage
n = int(sys.argv[1])
exec(open('gate_rows.py').read().split("rng = np.random.default_rng(11)")[0])
c = (np.arange(n) + .5) / n
X1, X2 = np.meshgrid(c, c, indexing='ij')
Lw = lower(X1, X2) | in_patch(X1, X2)
F = lambda A: np.fft.rfft2(A.astype(float)); IF = lambda Z: np.fft.irfft2(Z, s=(n, n))
cov = IF(F(Lw) * F(Lw)) > .5
wv = (np.arange(n) + 1) / n
W1, W2 = np.meshgrid(wv, wv, indexing='ij')
Wb = inW(W1, W2)
hole = ~cov
print('n=%d: lower-tier area %.6f ; hole of L+L: %.6f of the torus ; W (seam base) %.6f ; W inside the hole: %.4f%% ; hole outside W: %.6f'
      % (n, Lw.mean(), hole.mean(), Wb.mean(), 100 * (Wb & hole).sum() / max(Wb.sum(), 1), (hole & ~Wb).mean()), flush=True)
un = hole & ~Wb
lab, k = ndimage.label(un, structure=np.ones((3, 3)))
if k:
    sz = ndimage.sum(un, lab, range(1, k + 1)); order = np.argsort(sz)[::-1][:10]
    for o in order:
        idx = np.argwhere(lab == o + 1); w = (idx + 1) / n
        print('  unused hole component: area %.6f  w1 in [%.4f, %.4f]  w2 in [%.4f, %.4f]' % (sz[o] / n / n, w[:, 0].min(), w[:, 0].max(), w[:, 1].min(), w[:, 1].max()))
np.save('horizon/tier2_hole_%d.npy' % n, hole)

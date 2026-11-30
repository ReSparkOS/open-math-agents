"""Coverage-depth map of the current record witness S (L = 11/19 block, notch, crop, first patch, sloped cut, seam
lifts with the curved gate).  D(w) = max r such that w = x + z (mod 1) with x, z at depth > r inside S (depth =
distance to the complement).  Thin coverage (small D) marks the seams where sum regions meet; D = 0 is the hole.
Grid n x n on the physical torus; sums of cell centres land on the half-shifted grid."""
import sys, numpy as np
from scipy import ndimage
n = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
exec(open('gate_rows.py').read().split("rng = np.random.default_rng(11)")[0])
c = (np.arange(n) + .5) / n
X1, X2 = np.meshgrid(c, c, indexing='ij')
def new_tier(P1, P2):
    i = P1 >= .5; j = P2 >= .5
    X = 2 * P1 - i; Y = 2 * P2 - j
    return inW(X, Y) & ~(i & ~j) & ~(~i & j & ~in01(X, Y, 'curved'))
S = lower(X1, X2) | in_patch(X1, X2) | new_tier(X1, X2)
print('n=%d: witness area on the grid %.6f (certified floor 0.2989257506)' % (n, S.mean()), flush=True)
big = np.tile(S, (3, 3))
d = ndimage.distance_transform_edt(big)[n:2 * n, n:2 * n]          # distance (cells) to the nearest non-S cell, periodic
F = lambda A: np.fft.rfft2(A.astype(float))
radii = [0, 2, 4, 8, 12, 16, 24, 32, 48]
D = np.full((n, n), -1.0)
for r in radii:
    Sr = d > r
    conv = np.fft.irfft2(F(Sr) * F(Sr), s=(n, n))
    cov = conv > .5
    D[cov] = r
    print('r=%d cells (%.4f): S_r area %.5f ; sums cover %.6f of the torus ; uncovered %.6f' % (r, r / n, Sr.mean(), cov.mean(), 1 - cov.mean()), flush=True)
np.save('horizon/seam_map_deep_D_%d.npy' % n, D)
# thin set: covered at r=0 but not at r=2 cells; plus the hole (D = -1)
for lab, mask in (('hole (D<0)', D < 0), ('D<12 cells', D < 12), ('D<24 cells', D < 24), ('D<32 cells', D < 32)):
    L_, k = ndimage.label(mask, structure=np.ones((3, 3)))
    sizes = ndimage.sum(mask, L_, range(1, k + 1)); order = np.argsort(sizes)[::-1][:8]
    print('%s: area %.6f in %d components; largest:' % (lab, mask.mean(), k))
    for o in order:
        idx = np.argwhere(L_ == o + 1); w = (idx + 1) / n       # sum-grid coordinates w = (i + j + 1)/n
        print('   area %.6f  w1 in [%.4f, %.4f]  w2 in [%.4f, %.4f]' % (sizes[o] / n / n, w[:, 0].min(), w[:, 0].max(), w[:, 1].min(), w[:, 1].max()))
try:
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(7, 6.2))
    im = ax.imshow(np.where(D < 0, -1, D).T, origin='lower', extent=(0, 1, 0, 1), cmap='magma', vmin=-1, vmax=48, interpolation='nearest')
    fig.colorbar(im, ax=ax, label='coverage depth D (grid cells; -1 = hole)')
    ax.set_xlabel('w1 (sum of two physical points, mod 1)'); ax.set_ylabel('w2'); ax.set_title('Coverage depth of S+S, record witness (n=%d)' % n)
    fig.savefig('horizon/seam_map_deep_%d.png' % n, dpi=110, bbox_inches='tight')
    print('wrote horizon/seam_map_deep_%d.png' % n)
except Exception as ex:
    print('no plot:', ex)

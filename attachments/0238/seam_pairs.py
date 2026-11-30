"""Which pairs of pieces of the record witness cover a thin region R of the torus (sum coordinates w = x + z mod 1),
how deep, and what it would cost to clear R by deleting from one piece of each covering pair:
cost(A | B) = area(A ∩ (R - B)).  Gain bound for new lifts on R: (#tags/4) * area(R)."""
import sys, numpy as np
from scipy import ndimage
n = int(sys.argv[1]); box = [float(v) for v in sys.argv[2:6]]; dmax = float(sys.argv[6])   # w1lo w1hi w2lo w2hi (w2 may exceed 1: wraps)
exec(open('gate_rows.py').read().split("rng = np.random.default_rng(11)")[0])
c = (np.arange(n) + .5) / n
X1, X2 = np.meshgrid(c, c, indexing='ij')
old, new, t1, t2, *_ = classify(X1, X2)
s = X1 + X2
cut = X2 > t_ * (X1 - c_)
old0 = old & (X1 > .5) & (s > Af) & (s < Bf) & cut
old1 = old & (X1 > .5) & (s > Bf) & (X2 < .5)
old2 = old & (X1 < .5) & (X2 > .5)
zero = new & (t1 == 0) & (t2 == 0) & ~(X1 <= CROPX)
odd10 = new & (t1 == 1) & (t2 == 0)
odd01 = new & (t1 == 0) & (t2 == 1) & ~(2 * X1 + X2 < 7 / 4 - Lq / 2 + EP / 2 + HN)
patch = in_patch(X1, X2)
def lifts(P1, P2, tag):
    i = P1 >= .5; j = P2 >= .5; X = 2 * P1 - i; Y = 2 * P2 - j
    base = inW(X, Y)
    if tag == '00': return base & ~i & ~j
    if tag == '11': return base & i & j
    return base & ~i & j & in01(X, Y, 'curved')
pieces = {'old0': old0, 'old1': old1, 'old2': old2, 'zero': zero, 'odd10': odd10, 'odd01': odd01, 'patch': patch,
          'seam00': lifts(X1, X2, '00'), 'seam11': lifts(X1, X2, '11'), 'seam01': lifts(X1, X2, '01')}
S = np.zeros((n, n), bool)
for k, v in pieces.items(): S |= v
print('n=%d: areas ' % n + ', '.join('%s %.5f' % (k, v.mean()) for k, v in pieces.items()) + ' ; total %.6f' % S.mean(), flush=True)
dS = ndimage.distance_transform_edt(np.tile(S, (3, 3)))[n:2 * n, n:2 * n]
# region R on the sum grid (w index k <-> w = (k + 1)/n), intersected with the thin set D < dmax
wv = (np.arange(n) + 1) / n
W1, W2 = np.meshgrid(wv, wv, indexing='ij')
inbox = (W1 >= box[0]) & (W1 <= box[1]) & ((((W2 >= box[2]) & (W2 <= box[3]))) | ((W2 + 1 >= box[2]) & (W2 + 1 <= box[3])))
F = lambda A: np.fft.rfft2(A.astype(float))
IF = lambda Z: np.fft.irfft2(Z, s=(n, n))
D = np.full((n, n), -1.0)
for r in (0, 2, 4, 8, 12, 16, 24, 32):
    Sr = dS > r; D[IF(F(Sr) * F(Sr)) > .5] = r
R = inbox & (D < dmax)
print('R: box %s, D < %g cells: area %.6f (base units); D values in R: %s' % (box, dmax, R.mean(), np.unique(D[R])), flush=True)
# pair coverage of R, depth, and one-sided deletion costs
names = list(pieces)
Rf = F(R)
def flip(A):  # A^-(y) = A(-y) on the cell-centre grid: centre (i+.5)/n -> -(i+.5)/n = (n-1-i+.5)/n
    return A[::-1, ::-1]
rows = []
for a in range(len(names)):
    for b in range(a, len(names)):
        A, B = pieces[names[a]], pieces[names[b]]
        cov = (IF(F(A) * F(B)) > .5) & R
        if not cov.any(): continue
        # depth of this pair's coverage on R: largest r with (A_r + B_r) covering points of R
        dA = ndimage.distance_transform_edt(np.tile(A, (3, 3)))[n:2 * n, n:2 * n]; dB = ndimage.distance_transform_edt(np.tile(B, (3, 3)))[n:2 * n, n:2 * n]
        depth = 0
        for r in (1, 2, 4, 8, 12, 16, 24, 32):
            if ((IF(F(dA > r) * F(dB > r)) > .5) & R).any(): depth = r
        # cost of deleting from A the points x with (x + B) meeting R:  A ∩ (R - B); sum grid offset: w = x + z + 1/n
        RmB = IF(Rf * F(flip(B)))          # (R * B^-)(x) on a grid shifted by the centre offsets
        RmB = np.roll(np.roll(RmB > .5, 0, 0), 0, 1)
        costA = (A & RmB).mean()
        RmA = IF(Rf * F(flip(A))) > .5
        costB = (B & RmA).mean()
        rows.append((cov.mean() / max(R.mean(), 1e-12), names[a], names[b], depth, costA, costB))
rows.sort(reverse=True)
for fr, a, b, dep, ca, cb in rows:
    print('  %-6s + %-6s covers %5.1f%% of R, depth %2d cells ; delete from %s: %.5f  or from %s: %.5f' % (a, b, 100 * fr, dep, a, ca, b, cb))

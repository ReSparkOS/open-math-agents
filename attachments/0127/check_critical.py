"""Independent check of the one-score construction at the critical cut c = 31/24 (Critical-cut-optimum-for-the-two-score-family.md),
written from the .md only.  L = 5/12, h = D = 1/4, eps = 1e-9, eta = 1e-8, u = beta = 1e-5, k = 2e6, C = L + u.
Old: EHPS polygons (trim eps) below ordinary level c.  New: doubled bases v = (1-a, 1-b), eta < n < h, n = L - a - b;
tags (1,0),(0,1) everywhere; tag (0,0) where 0 < a < 1/3 and n > (1+beta) h (C-a)/(C-a/2).  Rank J = (C-a) (n/(C-a))^k.
Checks: (1) sumset exclusion; (2) all mixed returns p + q = 2r (p old, q new, r new): J(q) > (5/2) J(r), via logs;
(3) zero-sheet area by numerical integration and the total area."""
import sys, math
import numpy as np
from scipy.integrate import quad
c = 31 / 24; L = 3 - 2 * c; h = 0.25; eps = 1e-9; eta = 1e-8; u = 1e-5; beta = 1e-5; k = 2_000_000; C = L + u
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
def in_old(X):
    x, y = X[:, 0], X[:, 1]; s = x + y; out = np.zeros(len(X), np.int8)
    ok = (x > 0) & (x < 1) & (y > 0) & (y < 1) & (s < c)
    out[ok & (x > .5) & (s > 2 / 3) & (s < 7 / 6)] = 1
    out[ok & (x > .5) & (y < .5) & (s > 7 / 6 + eps)] = 2
    out[ok & (x < .5) & (y > .5) & (s > 7 / 6 + eps) & (2 * x + y > 1.5 + eps)] = 3
    return out
def in_V(W):
    a, b = 1 - W[:, 0], 1 - W[:, 1]; n = L - a - b
    return (a > 0) & (b > 0) & (n > eta) & (n < h)
def in_zero(W):
    a, b = 1 - W[:, 0], 1 - W[:, 1]; n = L - a - b
    return in_V(W) & (a < 1 / 3) & (n > (1 + beta) * h * (C - a) / (C - a / 2))
def sample(m, zero=False):
    out = np.empty((0, 2))
    while len(out) < m:
        W = rng.uniform(1 - L, 1, size=(6 * m, 2)); ok = in_zero(W) if zero else in_V(W); out = np.vstack([out, W[ok]])
    return out[:m]
def logJ(W):
    a, b = 1 - W[:, 0], 1 - W[:, 1]; n = L - a - b
    return np.log(C - a) + k * np.log(n / (C - a))
def sample_old(m):
    out = np.empty((0, 2))
    while len(out) < m:
        X = rng.uniform(0, 1, size=(4 * m, 2)); out = np.vstack([out, X[in_old(X) > 0]])
    return out[:m]
# (1) sumset exclusion
bad = 0
for _ in range(10):
    A_, B_ = sample_old(500000), sample_old(500000); bad += int(in_V(np.mod(A_ + B_, 1.0)).sum())
print('sumset exclusion: %d of 5000000 old pairs have {p+p\'} in V' % bad)
# (2) mixed returns
TAG = {'10': (1, 0), '01': (0, 1), '00': (0, 0)}
worst = {}; cnt = {}
for rep in range(30):
    for t, tv in TAG.items():
        Vq = sample(300000, zero=(t == '00')); q = (Vq + np.array(tv, float)) / 2
        Vr = sample(300000); p = np.mod(Vr - q, 1.0); kind = in_old(p); hit = kind > 0
        if not hit.any(): continue
        lr = logJ(Vq[hit]) - logJ(Vr[hit])
        for kd in (1, 2, 3):
            sel = kind[hit] == kd
            if sel.any():
                key = (('low', 'UR', 'UL')[kd - 1], t); cnt[key] = cnt.get(key, 0) + int(sel.sum())
                worst[key] = min(worst.get(key, np.inf), float(lr[sel].min()))
print('mixed returns (old polygon, tag of q): count, min log(J_q/J_r)   [need > log 2.5 = %.3f]' % math.log(2.5))
for key in sorted(worst): print('   %-12s %9d   %.3f' % (str(key), cnt[key], worst[key]))
# (3) zero-sheet area (physical = base / 4): b ranges over (max(0, L-a-h), L-a-nmin(a))
def width(a):
    nmin = (1 + beta) * h * (C - a) / (C - a / 2)
    lo_b = max(0.0, L - a - h); hi_b = L - a - nmin
    return max(0.0, hi_b - lo_b)
Z = (quad(width, 0, 1 / 6, epsabs=1e-15, epsrel=1e-13, limit=200)[0] + quad(width, 1 / 6, 1 / 3, epsabs=1e-15, epsrel=1e-13, limit=200)[0]) / 4
print('zero-sheet physical area %.12f   (limit claimed 5 ln(5/3)/96 - 7/288 = %.12f)' % (float(Z), 5 * math.log(5 / 3) / 96 - 7 / 288))

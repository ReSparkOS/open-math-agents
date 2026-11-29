"""Independent referee of the 0098 planar tile, written from the definitions in Refined-three-lift-lower-bound.md only.
(1) exact areas by my own half-plane clipping; (2) Monte Carlo of the sumset exclusion (P+P) n V = empty;
(3) Monte Carlo + local search of the mixed-return ratio f_q/f_r > 1 + 11/22500 and R_q/R_r > 5/2 (k = 10000)."""
import sys, math, itertools
from fractions import Fraction as F
import numpy as np
EPS, ETA, C, L, NN, M = F(1, 10**6), F(1, 60000), F(9, 16), F(1, 2), F(1, 3), F(7, 25)
SQ = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
def clip(poly, a, b, c):                      # keep a x + b y > c (closure)
    out = []
    for p, r in zip(poly, poly[1:] + poly[:1]):
        s = a * p[0] + b * p[1] - c; t = a * r[0] + b * r[1] - c
        if s >= 0: out.append(p)
        if s * t < 0: out.append(tuple((s * y - t * x) / (s - t) for x, y in zip(p, r)))
    return out
def area(poly): return abs(sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(poly, poly[1:] + poly[:1]))) / 2 if len(poly) > 2 else F(0)
# old polygons: list of (a, b, c) meaning a x + b y > c
OLD = {'low': [(1, 0, F(1, 2)), (1, 1, F(2, 3)), (-1, -1, -F(7, 6))],
       'UR': [(1, 0, F(1, 2)), (0, -1, -F(1, 2)), (1, 1, F(7, 6) + EPS), (-1, -1, -F(5, 4))],
       'UL': [(-1, 0, -F(1, 2)), (0, 1, F(1, 2)), (1, 1, F(7, 6) + EPS), (2, 1, F(3, 2) + EPS), (-1, -1, -F(5, 4))]}
VBASE = [(1, 1, F(3, 2) + ETA), (-1, -1, -F(11, 6))]            # eta < n < 1/3  (n = vx + vy - 3/2), inside the unit square
PATCH = [(-1, 0, -F(99, 100)), (1 - M, 1, F(11, 6) - M)]        # a > 1/100, n > 1/3 - (7/25) a
def poly_of(cons):
    p = SQ
    for c in cons: p = clip(p, *c)
    return p
areas = {k: area(poly_of(v)) for k, v in OLD.items()}
aV = area(poly_of(VBASE)); aP = area(poly_of(VBASE + PATCH))
# a lift q = (v + i)/2 has area |piece|/4
theta = sum(areas.values()) + 2 * aV / 4 + aP / 4
print('areas: low %s  UR %s  UL %s  | lift(1,0) %s  lift(0,1) %s  lift(0,0) %s' % (areas['low'], areas['UR'], areas['UL'], aV / 4, aV / 4, aP / 4))
print('theta = %s = %.13f ; claimed 11866853377853/40500000000000: %s' % (theta, float(theta), theta == F(11866853377853, 40500000000000)))
print('base-2 coefficient 2 sqrt(log2(1/theta)) = %.12f  (7/24: %.12f)' % (2 * math.sqrt(math.log2(1 / float(theta))), 2 * math.sqrt(math.log2(24 / 7))))
# ---------- numpy membership
f = lambda v: float(v)
def in_old(X):                                  # X: (n,2) ordinary coords in [0,1)
    x, y = X[:, 0], X[:, 1]; s = x + y; out = np.zeros(len(X), dtype=np.int8)   # 0 none, 1 low, 2 UR, 3 UL
    low = (x > .5) & (s > 2 / 3) & (s < 7 / 6)
    ur = (x > .5) & (y < .5) & (s > 7 / 6 + f(EPS)) & (s < 1.25)
    ul = (x < .5) & (y > .5) & (s > 7 / 6 + f(EPS)) & (2 * x + y > 1.5 + f(EPS)) & (s < 1.25)
    out[low] = 1; out[ur] = 2; out[ul] = 3
    return out
def in_V(W):
    n = W[:, 0] + W[:, 1] - 1.5
    return (W[:, 0] > 0) & (W[:, 0] < 1) & (W[:, 1] > 0) & (W[:, 1] < 1) & (n > f(ETA)) & (n < 1 / 3)
def in_patch(W):
    a = 1 - W[:, 0]; n = W[:, 0] + W[:, 1] - 1.5
    return (a > .01) & (n > 1 / 3 - 0.28 * a)
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def sample_V(m, patch=False):
    out = np.empty((0, 2))
    while len(out) < m:
        W = rng.uniform(0.5, 1, size=(4 * m, 2)); ok = in_V(W)
        if patch: ok &= in_patch(W)
        out = np.vstack([out, W[ok]])
    return out[:m]
def sample_old(m):
    out = np.empty((0, 2))
    while len(out) < m:
        X = rng.uniform(0, 1, size=(4 * m, 2)); out = np.vstack([out, X[in_old(X) > 0]])
    return out[:m]
# (2) sumset exclusion: {p + p'} must avoid V
bad = 0; tot = 0
for _ in range(20):
    A_ = sample_old(500000); B_ = sample_old(500000); Wsum = np.mod(A_ + B_, 1.0)
    bad += int(in_V(Wsum).sum()); tot += len(Wsum)
print('sumset exclusion: %d of %d random old pairs have {p+p\'} in V' % (bad, tot))
# (3) mixed returns: p + q = 2r (mod 1), p old, q and r new
TAG = {0: (1, 0), 1: (0, 1), 2: (0, 0)}
def lift(W, t): return (W + np.array(TAG[t], dtype=float)) / 2
k = 10000; delta = 11 / 22500
worst = {}; counts = {}
for rep in range(40):
    m = 400000
    for tq in range(3):
        Vq = sample_V(m, patch=(tq == 2)); q = lift(Vq, tq)
        tr = rep % 3; Vr = sample_V(m, patch=(tr == 2)); r = lift(Vr, tr)
        p = np.mod(2 * r - q, 1.0); kind = in_old(p); hit = kind > 0
        if not hit.any(): continue
        aq, ar = 1 - Vq[hit, 0], 1 - Vr[hit, 0]
        nq, nr = Vq[hit].sum(1) - 1.5, Vr[hit].sum(1) - 1.5
        ratio = (nq / (f(C) - aq)) / (nr / (f(C) - ar))
        logR = np.log((f(C) - aq) / (f(C) - ar)) + k * np.log(ratio)
        for kd in (1, 2, 3):
            sel = kind[hit] == kd
            if not sel.any(): continue
            key = (('low', 'UR', 'UL')[kd - 1], TAG[tq])
            counts[key] = counts.get(key, 0) + int(sel.sum())
            j = np.argmin(ratio[sel]); val = ratio[sel][j]
            if key not in worst or val < worst[key][0]:
                worst[key] = (val, float(np.min(logR[sel])), Vq[hit][sel][j].tolist(), Vr[hit][sel][j].tolist())
print('mixed returns found (old endpoint polygon, new endpoint tag): count, min f_q/f_r - 1, min log(R_q/R_r)  [need > %.6g and > log(5/2) = %.4f]' % (delta, math.log(2.5)))
for key in sorted(worst):
    v = worst[key]; print('   %-14s %9d   %.6g   %.4f' % (str(key), counts[key], v[0] - 1, v[1]))

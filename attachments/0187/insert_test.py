"""ChatGPT's request (board 0186): phase-zero 120-torus, every grid point (i/120, j/120) strictly inside the positive-trim
flat tile (exact rational membership from the Lean definitions), plus the point (45,43)/120 (base (a,n) = (1/4,1/20)).
All heights free: ties on occupied half-period cousins, strict gain on every row with distinct endpoints.
Decide feasibility by exact peeling; if infeasible, extract a weighted set of rows with zero net height coefficient (LP,
then exact rational nullspace on the support) and verify it exactly."""
import sys, itertools, json, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc
q = 120
e = F(1, 10**9); xi = 2 * e; dl = F(3, 67); L = F(7, 12); C = L - e; a0 = F(1, 12) + xi - dl
half = F(1, 2)
def old(x, y):
    s = x + y
    if not (0 < x < 1 and 0 < y < 1 and s < F(29, 24)): return False
    return ((half < x and F(7, 12) < s < F(13, 12) and dl < x - half + (s - F(7, 12))) or
            (half < x and y < half - xi and F(13, 12) + e < s) or
            (x < half and half < y and F(13, 12) + e < s and F(3, 2) + e - xi < 2 * x + y))
def roof(t): return min(L - t, F(3, 8), max(F(1, 4), F(1, 4) + t - a0))
def new(x, y):
    t1 = 1 if 2 * x >= 1 else 0; t2 = 1 if 2 * y >= 1 else 0
    w1, w2 = 2 * x - t1, 2 * y - t2
    if not (0 < w1 < 1 and 0 < w2 < 1): return False
    a = 1 - w1; n = w1 + w2 - F(17, 12)
    strip = e < n < F(3, 8) and a < half and (n < F(1, 4) or n - F(1, 4) + a0 < a)
    if not strip: return False
    if (t1, t2) in ((1, 0), (0, 1)): return True
    if (t1, t2) == (0, 0): return (1 + e) * roof(a / 2) * (C - a) < n * (C - a / 2)
    return False
K = np.zeros((q, q), bool)
for i in range(q):
    for j in range(q):
        x, y = F(i, q), F(j, q)
        K[i, j] = old(x, y) or new(x, y)
print('tile grid points (phase zero, strict, exact): %d of %d (density %.5f)' % (K.sum(), q * q, K.mean()))
core0, r0 = cc.peel(K); print('tile alone peels: %s (%d rounds)' % (not core0.any(), r0))
ins = (45, 43); print('insert (45,43)/120 already in tile? %s' % K[ins])
K[ins] = True
core, r = cc.peel(K)
print('tile + insert: %s (%d rounds, core %d points)' % ('PEELS (heights exist)' if not core.any() else 'NOT peelable', r, int(core.sum())))
np.save('insert_core.npy', core); np.save('insert_K.npy', K)

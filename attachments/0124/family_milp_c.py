"""Family ceiling with a general cut level c in (7/6, 17/12)  (extension (1) of board 0120).
P = EHPS tile (eps = 1e-6) with ordinary level s < c.  V_c = {v in (0,1)^2 : 2c-1 < v_x + v_y < 11/6} is in the hole of P+P
for every such c; its one-bit lifts re-create the removed cap exactly.  For c < 5/4 the base coordinates span more than 1/2,
so some all-new rows wrap: v_x + v_z - 2 v_y = +-(1,-1) (one-bit endpoints with tags (1,0),(0,1), middle any tag; the other
wraps are impossible by level counting).  Such a row needs max(J_x, J_z) > J_y; here the sufficient linear form
J_x + J_z >= 2(1+delta) J_y is imposed.  usage: family_milp_c.py M c_num/c_den delta time_limit"""
import sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
M = int(sys.argv[1]); c = F(sys.argv[2]); delta = float(sys.argv[3]); TL = float(sys.argv[4])
EPS = F(1, 10 ** 6)
def old_poly(x, y):
    s = x + y
    if not (0 < x < 1 and 0 < y < 1) or s >= c: return 0
    if x > F(1, 2) and F(2, 3) < s < F(7, 6): return 1
    if x > F(1, 2) and y < F(1, 2) and s > F(7, 6) + EPS: return 2
    if x < F(1, 2) and y > F(1, 2) and s > F(7, 6) + EPS and 2 * x + y > F(3, 2) + EPS: return 3
    return 0
hi_ab = 3 - 2 * c          # a + b < 3 - 2c  <=>  v-level > 2c - 1
pts = []
for i in range(M):
    for j in range(M):
        a = F(2 * i + 1, 2 * M); b = F(2 * j + 1, 2 * M)
        if F(1, 6) < a + b < hi_ab and a < 1 and b < 1: pts.append((i, j, a, b))
n = len(pts); ID = {(p[0], p[1]): k for k, p in enumerate(pts)}
base = [(1 - a, 1 - b) for _, _, a, b in pts]
TAGS = {'10': (1, 0), '01': (0, 1), '00': (0, 0)}
pairs = {t: [] for t in TAGS}
for t, (tx, ty) in TAGS.items():
    for qi, (vqx, vqy) in enumerate(base):
        qx, qy = (vqx + tx) / 2, (vqy + ty) / 2
        for ri, (vrx, vry) in enumerate(base):
            if old_poly((vrx - qx) % 1, (vry - qy) % 1): pairs[t].append((qi, ri))
# wrapped all-new rows: grid indices i_x + i_z - 2 i_y = -+M (a-coordinate), j_x + j_z - 2 j_y = +-M
wraps = []
for (ix, jx), kx in ID.items():
    for (iz, jz), kz in ID.items():
        if kz < kx: continue
        for sgn in (1, -1):
            si, sj = ix + iz + sgn * M, jx + jz - sgn * M
            if si % 2 or sj % 2: continue
            ky = ID.get((si // 2, sj // 2))
            if ky is not None and ky != kx and ky != kz: wraps.append((kx, ky, kz))
rows, cols, vals, lo, hi = [], [], [], [], []
def add(coefs, l, u):
    r = len(lo)
    for cc, v in coefs: rows.append(r); cols.append(cc); vals.append(v)
    lo.append(l); hi.append(u)
Jmax = 1e4; BIG = (1 + delta) * Jmax
for t in ('10', '01'):
    for qi, ri in pairs[t]: add([(qi, 1.0), (ri, -(1 + delta))], 0.0, np.inf)
for qi, ri in pairs['00']: add([(qi, 1.0), (ri, -(1 + delta)), (n + qi, -BIG)], -BIG, np.inf)
MODE = sys.argv[5] if len(sys.argv) > 5 else 'linear'
nb = 0
if MODE == 'linear':
    for kx, ky, kz in wraps: add([(kx, 1.0), (kz, 1.0), (ky, -2 * (1 + delta))], 0.0, np.inf)
elif MODE == 'disjunctive':          # exact: max(J_x, J_z) >= (1+delta) J_y, one binary per wrapped row
    nb = len(wraps)
    for w_i, (kx, ky, kz) in enumerate(wraps):
        bvar = 2 * n + w_i
        add([(kx, 1.0), (ky, -(1 + delta)), (bvar, BIG)], 0.0, np.inf)        # b=0 -> J_x >= (1+d) J_y
        add([(kz, 1.0), (ky, -(1 + delta)), (bvar, -BIG)], -BIG, np.inf)      # b=1 -> J_z >= (1+d) J_y
ncv = 0
for (i, j), k in ID.items():
    for (du, dv), (w1, w2) in [((1, 0), ((0, 1), (1, -1))), ((0, 1), ((1, 0), (-1, 1))), ((1, -1), ((1, 0), (0, -1)))]:
        u, v = (i, j), (i + du, j + dv); w, w2p = (i + w1[0], j + w1[1]), (i + w2[0], j + w2[1])
        if all(x in ID for x in (u, v, w, w2p)):
            add([(ID[w], 1.0), (ID[w2p], 1.0), (ID[u], -1.0), (ID[v], -1.0)], 0.0, np.inf); ncv += 1
A = coo_matrix((vals, (rows, cols)), shape=(len(lo), 2 * n + nb)).tocsr()
res = milp(np.r_[np.zeros(n), -np.ones(n), np.zeros(nb)], constraints=LinearConstraint(A, np.array(lo), np.array(hi)),
           integrality=np.r_[np.zeros(n), np.ones(n), np.ones(nb)],
           bounds=Bounds(np.r_[np.ones(n), np.zeros(n), np.zeros(nb)], np.r_[np.full(n, Jmax), np.ones(n), np.ones(nb)]), options={'time_limit': TL})
cell = 1.0 / M ** 2
if res.x is None:
    print('c=%s M=%d: |V_c| grid %d pts, wraps %d: NO FEASIBLE SOLUTION (%s)' % (c, M, n, len(wraps), res.message[:50])); sys.exit()
z = res.x[n:2 * n] > 0.5
print('c=%s (%.4f) M=%d: %d pts in V_c (area %.4f), mixed pairs %s, wrapped rows %d -> best zero-bit gain %.5f physical  [status %d, %s]'
      % (c, float(c), M, n, n * cell, {t: len(v) for t, v in pairs.items()}, len(wraps), z.sum() * cell / 4, res.status, res.message[:40]))

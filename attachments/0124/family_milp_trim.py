"""Extension (2) of board 0120: allow deleting cells of the LOW old polygon (cut c = 5/4).  A deleted cell removes every
mixed return whose old point lies in it (zero-bit and one-bit alike).  Objective: zero-bit gain (base area / 4) minus the
deleted old area.  Grid MILP, exploration only.  usage: family_milp_trim.py M delta time_limit"""
import sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
M = int(sys.argv[1]); delta = float(sys.argv[2]); TL = float(sys.argv[3]); EPS = F(1, 10 ** 6); c = F(5, 4)
def old_poly(x, y):
    s = x + y
    if not (0 < x < 1 and 0 < y < 1) or s >= c: return 0
    if x > F(1, 2) and F(2, 3) < s < F(7, 6): return 1
    if x > F(1, 2) and y < F(1, 2) and s > F(7, 6) + EPS: return 2
    if x < F(1, 2) and y > F(1, 2) and s > F(7, 6) + EPS and 2 * x + y > F(3, 2) + EPS: return 3
    return 0
pts = [(i, j, F(2 * i + 1, 2 * M), F(2 * j + 1, 2 * M)) for i in range(M) for j in range(M)]
pts = [p for p in pts if F(1, 6) < p[2] + p[3] < F(1, 2)]
n = len(pts); ID = {(p[0], p[1]): k for k, p in enumerate(pts)}
base = [(1 - a, 1 - b) for _, _, a, b in pts]
cells = {}                                   # low-polygon cell index (floor(Kx), floor(Ky)) -> variable
def cell_of(px, py):
    key = (int(px * M), int(py * M))
    if key not in cells: cells[key] = len(cells)
    return cells[key]
pairs = []                                   # (tag, qi, ri, cell or None)
for t, (tx, ty) in {'10': (1, 0), '01': (0, 1), '00': (0, 0)}.items():
    for qi, (vqx, vqy) in enumerate(base):
        qx, qy = (vqx + tx) / 2, (vqy + ty) / 2
        for ri, (vrx, vry) in enumerate(base):
            px, py = (vrx - qx) % 1, (vry - qy) % 1
            k = old_poly(px, py)
            if k: pairs.append((t, qi, ri, cell_of(px, py) if k == 1 else None))
nc = len(cells)
# exact area of each low cell (cell square intersected with the low polygon), by fine sampling
def low_area(key, S=12):
    i, j = key; cnt = 0
    for u in range(S):
        for v in range(S):
            x = F(i * S + u, M * S) + F(1, 2 * M * S); y = F(j * S + v, M * S) + F(1, 2 * M * S)
            cnt += old_poly(x, y) == 1
    return cnt / (S * S) / M ** 2
carea = np.array([low_area(k) for k in sorted(cells, key=cells.get)])
rows, cols, vals, lo, hi = [], [], [], [], []
def add(coefs, l, u):
    r = len(lo)
    for cc, v in coefs: rows.append(r); cols.append(cc); vals.append(v)
    lo.append(l); hi.append(u)
Jmax = 1e4; BIG = (1 + delta) * Jmax
Zof = lambda q: n + q; Yof = lambda cidx: 2 * n + cidx           # y = 1 means the cell is KEPT
for t, qi, ri, ce in pairs:
    coefs = [(qi, 1.0), (ri, -(1 + delta))]; rhs = 0.0
    if t == '00': coefs.append((Zof(qi), -BIG)); rhs -= BIG
    if ce is not None: coefs.append((Yof(ce), -BIG)); rhs -= BIG
    add(coefs, rhs, np.inf)
for (i, j), k in ID.items():
    for (du, dv), (w1, w2) in [((1, 0), ((0, 1), (1, -1))), ((0, 1), ((1, 0), (-1, 1))), ((1, -1), ((1, 0), (0, -1)))]:
        u, v = (i, j), (i + du, j + dv); w, w2p = (i + w1[0], j + w1[1]), (i + w2[0], j + w2[1])
        if all(x in ID for x in (u, v, w, w2p)): add([(ID[w], 1.0), (ID[w2p], 1.0), (ID[u], -1.0), (ID[v], -1.0)], 0.0, np.inf)
nv = 2 * n + nc
A = coo_matrix((vals, (rows, cols)), shape=(len(lo), nv)).tocsr()
cell = 1.0 / M ** 2
obj = np.r_[np.zeros(n), -np.full(n, cell / 4), -carea]     # maximize gain - deleted = gain + kept - const
res = milp(obj, constraints=LinearConstraint(A, np.array(lo), np.array(hi)), integrality=np.r_[np.zeros(n), np.ones(2 * n + nc - n)],
           bounds=Bounds(np.r_[np.ones(n), np.zeros(n + nc)], np.r_[np.full(n, Jmax), np.ones(n + nc)]), options={'time_limit': TL})
if res.x is None: print('no solution', res.message); sys.exit()
z = res.x[n:2 * n] > 0.5; y = res.x[2 * n:] > 0.5
gain = z.sum() * cell / 4; deleted = carea[~y].sum()
print('M=%d: low cells %d (area %.4f); best: zero-bit gain %.5f, deleted old area %.5f, NET %.5f  (no-trim optimum at this M: see family_milp.py)  [status %d %s]'
      % (M, nc, carea.sum(), gain, deleted, gain - deleted, res.status, res.message[:40]))

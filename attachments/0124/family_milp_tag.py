"""How far can the 'cut at 5/4 + lifts + zero-bit patch' family go?  (grid MILP, exploration only)
Within this family a set S = P u (one-bit lifts of V) u (zero-bit lift of Z), Z in V, is admissible for the height
H = A + D*J(v) + |v|^2/2 on new points iff (up to margins) there is a CONVEX J > 0 on V with
   J(v_q) >= (1+delta) J(v_r)  for every mixed return  p + q = 2r  (p old, q new with tag t, r new),
because all-new rows need J midpoint-convex on V, and powers J^m keep convexity while boosting the ratio past 5/2.
One-bit tags cover all of V, so their constraints hold for every v_q in V; zero-bit constraints only for v_q in Z.
Here: grid on V in (a,b) = (1 - v_x, 1 - v_y), PL-convex J on the grid triangulation, maximize |Z|."""
import sys, itertools, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
M = int(sys.argv[1]); delta = float(sys.argv[2]) if len(sys.argv) > 2 else 0.02
EPS = F(1, 10 ** 6); C54 = F(5, 4)
def old_poly(x, y):
    s = x + y
    if not (0 < x < 1 and 0 < y < 1) or s >= C54: return 0
    if x > F(1, 2) and F(2, 3) < s < F(7, 6): return 1                       # low
    if x > F(1, 2) and y < F(1, 2) and s > F(7, 6) + EPS: return 2            # upper right
    if x < F(1, 2) and y > F(1, 2) and s > F(7, 6) + EPS and 2 * x + y > F(3, 2) + EPS: return 3   # upper left
    return 0
pts = []
for i in range(M):
    for j in range(M):
        a = F(2 * i + 1, 2 * M); b = F(2 * j + 1, 2 * M)
        if F(1, 6) < a + b < F(1, 2): pts.append((i, j, a, b))
n = len(pts); ID = {(p[0], p[1]): k for k, p in enumerate(pts)}
base = [(1 - a, 1 - b) for _, _, a, b in pts]
OPT = sys.argv[4] if len(sys.argv) > 4 else '00'
TAGS = {'10': (1, 0), '01': (0, 1), OPT: tuple(int(ch) for ch in OPT)}
pairs = {t: [] for t in TAGS}; kinds = {}
t0 = time.time()
for t, (tx, ty) in TAGS.items():
    for qi, (vqx, vqy) in enumerate(base):
        qx, qy = (vqx + tx) / 2, (vqy + ty) / 2
        for ri, (vrx, vry) in enumerate(base):
            px, py = (vrx - qx) % 1, (vry - qy) % 1
            k = old_poly(px, py)
            if k:
                pairs[t].append((qi, ri)); kinds[(t, k)] = kinds.get((t, k), 0) + 1
print('M=%d: %d grid points in V; mixed pairs %s; by (tag, old polygon) %s  [%.0fs]' % (M, n, {t: len(v) for t, v in pairs.items()}, kinds, time.time() - t0))
# variables: J_0..J_{n-1}, z_0..z_{n-1}
rows, cols, vals, lo, hi = [], [], [], [], []
def add(coefs, l, u):
    r = len(lo)
    for c, v in coefs: rows.append(r); cols.append(c); vals.append(v)
    lo.append(l); hi.append(u)
Jmax = 1e4; BIG = (1 + delta) * Jmax
for t in ('10', '01'):
    for qi, ri in pairs[t]: add([(qi, 1.0), (ri, -(1 + delta))], 0.0, np.inf)
for qi, ri in pairs[OPT]: add([(qi, 1.0), (ri, -(1 + delta)), (n + qi, -BIG)], -BIG, np.inf)
# PL convexity on the grid triangulation (diagonals along (1,-1)): for every interior edge, parallelogram rule J(w)+J(w') >= J(u)+J(v)
ncv = 0
for (i, j), k in ID.items():
    for (du, dv), (w1, w2) in [((1, 0), ((0, 1), (1, -1))), ((0, 1), ((1, 0), (-1, 1))), ((1, -1), ((1, 0), (0, -1)))]:
        u, v = (i, j), (i + du, j + dv)
        w, w2p = (i + w1[0], j + w1[1]), (i + w2[0], j + w2[1])
        if all(x in ID for x in (u, v, w, w2p)):
            add([(ID[w], 1.0), (ID[w2p], 1.0), (ID[u], -1.0), (ID[v], -1.0)], 0.0, np.inf); ncv += 1
A = coo_matrix((vals, (rows, cols)), shape=(len(lo), 2 * n)).tocsr()
cons = LinearConstraint(A, np.array(lo), np.array(hi))
bounds = Bounds(np.r_[np.ones(n), np.zeros(n)], np.r_[np.full(n, Jmax), np.ones(n)])
integrality = np.r_[np.zeros(n), np.ones(n)]
cobj = np.r_[np.zeros(n), -np.ones(n)]
# current construction for comparison: zero-bit patches of 0098 and 0101 (in a,b,n)
def cur(a, b):
    nn = F(1, 2) - a - b
    p6 = a > F(1, 100) and nn > F(1, 3) - F(7, 25) * a
    p7 = F(9, 50) < a < F(121, 400) and F(1, 6) - F(18, 25) * a < b < min(F(143, 2000) - a / 5, F(121, 1000) - 2 * a / 5)
    return p6 or p7
ncur = sum(1 for _, _, a, b in pts if cur(a, b))
print('   convexity constraints %d; total rows %d; current patches (0098 + 0101) cover %d grid points' % (ncv, len(lo), ncur))
t0 = time.time()
res = milp(cobj, constraints=cons, integrality=integrality, bounds=bounds, options={'time_limit': float(sys.argv[3]) if len(sys.argv) > 3 else 600, 'disp': False})
print('   optional tag:', OPT)
print('   MILP status %s (%s) in %.0fs' % (res.status, res.message[:60], time.time() - t0))
if res.x is not None:
    z = res.x[n:] > 0.5; J = res.x[:n]
    cell = 1.0 / M ** 2
    print('   best |Z|: %d grid points = base area %.5f -> physical gain %.5f  (current patches: %d points = %.5f physical);  |V| = %.5f'
          % (z.sum(), z.sum() * cell, z.sum() * cell / 4, ncur, ncur * cell / 4, n * cell))
    import json
    json.dump(dict(M=M, delta=delta, Z=[[float(pts[k][2]), float(pts[k][3])] for k in range(n) if z[k]], J=J.tolist(),
                   pts=[[float(p[2]), float(p[3])] for p in pts]), open('family_M%d.json' % M, 'w'))
    # describe Z in (a, n)
    za = [float(pts[k][2]) for k in range(n) if z[k]]; zn = [float(F(1, 2) - pts[k][2] - pts[k][3]) for k in range(n) if z[k]]
    if za: print('   Z spans a in [%.3f, %.3f], n in [%.3f, %.3f]' % (min(za), max(za), min(zn), max(zn)))

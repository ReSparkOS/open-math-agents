"""Fixed-height tile search (board 0072/0073): fix a bounded height h on the torus [0,1)^d, then find the largest grid
set containing no violating row.  A modular row is (x, y, z) with x + z = 2y (mod 1); it violates h if
    Dh = h(x) + h(z) - 2 h(y) < |x - z|^2      (ordinary representatives in [0,1)^d),
repeated endpoints x = z included (then y is a half-period cousin of x and the requirement is Dh >= 0).
For a fixed height this is a 3-uniform independent-set problem (no ranks): CP-SAT maximises the number of grid points
subject to "not all of x, y, z" for every violating row.

Heights (board 0072, EHPS eq. 4.2 and its 3D test):
  d = 2:  h = (24/eps^2) s^2 + 6 g(x1)                 s = x1 + x2, g(u) = (u mod 1/2)^2
  d = 3:  h = A s^2 + B (g(x1) + g(x2)),  A = 22/eps^2, B = 8,  s = x1 + x2 + x3
usage: fixed_height_search.py d q eps secs [--tile]   (--tile: also report the published planar tile's sample, d = 2)
"""
import sys, time, itertools
from fractions import Fraction as Q
import numpy as np
from ortools.sat.python import cp_model
d, q = int(sys.argv[1]), int(sys.argv[2]); eps = Q(sys.argv[3]); secs = float(sys.argv[4])
phase = [Q(1, 7), Q(2, 11), Q(3, 13)][:d]
pts = list(itertools.product(range(q), repeat=d)); N = len(pts); ID = {p: k for k, p in enumerate(pts)}
X = np.array([[(p[k] + float(phase[k])) / q for k in range(d)] for p in pts])
g = lambda u: np.mod(u, 0.5) ** 2
s = X.sum(axis=1); e2 = float(eps) ** 2
if d == 2: H = (24 / e2) * s ** 2 + 6 * g(X[:, 0])
else:      H = (22 / e2) * s ** 2 + 8 * (g(X[:, 0]) + g(X[:, 1]))
half = q // 2 if q % 2 == 0 else None
shifts = list(itertools.product([0, half], repeat=d)) if half else [tuple([0] * d)]
inv2 = None if q % 2 == 0 else pow(2, -1, q)
viol = []; rows = 0; tol = 1e-9
P = np.array(pts)
for a in range(N):
    xa = P[a]
    for c in range(a, N):
        xc = P[c]
        ssum = xa + xc
        if q % 2 == 0:
            if np.any(ssum % 2): continue
            b0 = ssum // 2
            mids = [tuple((b0 + np.array(sh)) % q) for sh in shifts]
        else:
            mids = [tuple((ssum * inv2) % q)]
        for m in mids:
            b = ID[m]
            if a == c and b == a: continue
            if a != c and (b == a or b == c): continue
            rows += 1
            need = 0.0 if a == c else float(np.sum((X[a] - X[c]) ** 2))
            if H[a] + H[c] - 2 * H[b] < need - tol: viol.append((a, b, c))
print('d=%d q=%d eps=%s: %d points, %d rows, %d violating rows' % (d, q, eps, N, rows, len(viol))); sys.stdout.flush()
m = cp_model.CpModel(); sv = [m.NewBoolVar('s%d' % k) for k in range(N)]
for (a, b, c) in viol:
    lits = list({a: 0, b: 0, c: 0}.keys())
    m.AddBoolOr([sv[k].Not() for k in lits])
tile = None
if '--tile' in sys.argv and d == 2:
    exec(open('analyze_witness.py').read().split("W = json.load")[0])
    REG = source_regions(eps=eps)
    tile = [k for k, p in enumerate(pts) if any(inside(R, ((p[0] + phase[0]) / q, (p[1] + phase[1]) / q)) for R in REG)]
    bad = sum(1 for (a, b, c) in viol if a in set(tile) and b in set(tile) and c in set(tile))
    print('  published tile sample: %d points (density %.4f; exact area %.4f); violating rows inside it: %d'
          % (len(tile), len(tile) / N, float(Q(7, 24) - 7 * eps / 12 + 3 * eps * eps / 4), bad)); sys.stdout.flush()
    for k in tile: m.AddHint(sv[k], 1)
m.Maximize(sum(sv))
so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = secs; so.parameters.num_workers = 3
t0 = time.time(); r = so.Solve(m)
best = int(round(so.ObjectiveValue())) if r in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
if best and '--save' in sys.argv:
    import json
    json.dump(dict(d=d, q=q, eps=str(eps), phase=[str(v) for v in phase], points=[list(pts[k]) for k in range(N) if so.Value(sv[k])]),
              open(sys.argv[sys.argv.index('--save') + 1], 'w'))
print('  largest violation-free set: %s points (density %s), bound %d, %s, %.0fs'
      % (best, ('%.4f' % (best / N)) if best else '-', int(so.BestObjectiveBound()), so.StatusName(r), time.time() - t0))

"""Refinement test for a fixed-height grid set (is a high grid density a discretisation artefact?).
Take a saved q-grid set S, thicken every point to its grid cell, resample the union at q' = k*q with a generic phase,
and compute (CP-SAT) the largest subset of the refined points containing no violating row for the same fixed height.
Compare with the published tile treated the same way (its q-grid sample thickened and refined).
usage: refine_test.py saved.json k secs
"""
import sys, json, itertools, time
from fractions import Fraction as Q
import numpy as np
from ortools.sat.python import cp_model
W = json.load(open(sys.argv[1])); k = int(sys.argv[2]); secs = float(sys.argv[3])
d, q, eps = W['d'], W['q'], Q(W['eps']); qq = k * q
ph2 = [Q(3, 17), Q(5, 19), Q(7, 23)][:d]
def height(X):
    s = X.sum(axis=1); e2 = float(eps) ** 2; g = lambda u: np.mod(u, 0.5) ** 2
    return (24 / e2) * s ** 2 + 6 * g(X[:, 0]) if d == 2 else (22 / e2) * s ** 2 + 8 * (g(X[:, 0]) + g(X[:, 1]))
def best_subset(cells, label):
    # refined points: those of the qq-grid (phase ph2) lying in a selected q-cell
    sel = set(map(tuple, cells))
    pts = [p for p in itertools.product(range(qq), repeat=d) if tuple(v // k for v in p) in sel]
    ID = {p: i for i, p in enumerate(pts)}; N = len(pts)
    X = np.array([[(p[j] + float(ph2[j])) / qq for j in range(d)] for p in pts]); H = height(X)
    P = np.array(pts); half = qq // 2; shifts = list(itertools.product([0, half], repeat=d))
    viol = 0; m = cp_model.CpModel(); sv = [m.NewBoolVar('') for _ in range(N)]
    for a in range(N):
        for c in range(a, N):
            ssum = P[a] + P[c]
            if np.any(ssum % 2): continue
            b0 = ssum // 2
            for sh in shifts:
                mpt = tuple((b0 + np.array(sh)) % qq)
                b = ID.get(mpt)
                if b is None or (a == c and b == a) or (a != c and (b == a or b == c)): continue
                need = 0.0 if a == c else float(np.sum((X[a] - X[c]) ** 2))
                if H[a] + H[c] - 2 * H[b] < need - 1e-9:
                    viol += 1; m.AddBoolOr([sv[i].Not() for i in {a: 0, b: 0, c: 0}])
    m.Maximize(sum(sv))
    so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = secs; so.parameters.num_workers = 3
    r = so.Solve(m); best = int(round(so.ObjectiveValue()))
    print('%s: %d cells -> %d refined points at q=%d (density of the thickened set %.4f); violating rows among them %d;'
          ' largest violation-free subset %d (density %.4f), bound %d, %s'
          % (label, len(cells), N, qq, N / qq ** d, viol, best, best / qq ** d, int(so.BestObjectiveBound()), so.StatusName(r)))
    sys.stdout.flush()
best_subset(W['points'], 'fixed-height grid optimum (q=%d)' % q)
if d == 2:
    exec(open('analyze_witness.py').read().split("W = json.load")[0])
    REG = source_regions(eps=eps); ph = [Q(v) for v in W['phase']]
    tile = [[i, j] for i in range(q) for j in range(q) if any(inside(R, ((i + ph[0]) / q, (j + ph[1]) / q)) for R in REG)]
    best_subset(tile, 'published tile sample (q=%d)' % q)

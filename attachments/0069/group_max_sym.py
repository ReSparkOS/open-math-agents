"""Largest admissible subset of (Z/p)^2, p an odd prime, with exact affine symmetry breaking (referee tool for 0067).

Odd order: doubling classes are single points, and every pair x != z has exactly one middle y = (x + z)/2.
S is admissible iff its points have a strict total order ('height', rank 0 = highest) such that no point is above both
endpoints of a triple it is the middle of: min(t(x), t(z)) < t(y) in deletion-rank terms (rank = deletion step, the
highest point is deleted first).  Ties never help (refining an order keeps strict inequalities), so ranks are distinct.
Symmetry (AGL(2, p) preserves admissibility and the order): translate the highest point to 0; map the second highest to
(1, 0) by GL(2, p); the stabiliser {[[1, b], [0, d]]} of (1, 0) maps the third highest to (0, 1) or leaves it at (x, 0).
The third highest cannot be (-1, 0) = 2*0 - (1, 0)... (it would make 0 the middle of (1,0) and (p-1,0) with 0 above both).
usage: group_max_sym.py p target [secs]
"""
import sys, time
from ortools.sat.python import cp_model
p, target = int(sys.argv[1]), int(sys.argv[2]); T = float(sys.argv[3]) if len(sys.argv) > 3 else 1800
P = [(i, j) for i in range(p) for j in range(p)]; ID = {q: k for k, q in enumerate(P)}; N = len(P)
inv2 = pow(2, -1, p)
mid = lambda x, z: (((x[0] + z[0]) * inv2) % p, ((x[1] + z[1]) * inv2) % p)
m = cp_model.CpModel()
s = [m.NewBoolVar('s%d' % k) for k in range(N)]
t = [m.NewIntVar(0, N - 1, 't%d' % k) for k in range(N)]
m.AddAllDifferent(t)
ntri = 0
for x in range(N):
    for z in range(x + 1, N):
        y = ID[mid(P[x], P[z])]
        ux = m.NewBoolVar(''); m.Add(t[x] < t[y]).OnlyEnforceIf(ux)
        uz = m.NewBoolVar(''); m.Add(t[z] < t[y]).OnlyEnforceIf(uz)
        m.AddBoolOr([s[x].Not(), s[y].Not(), s[z].Not(), ux, uz]); ntri += 1
# line cuts: every line has p points and carries at most (p - 1)/2 + 1
dirs = [(1, 0)] + [(k, 1) for k in range(p)]
for d in dirs:
    done = set()
    for q0 in P:
        if q0 in done: continue
        line = [((q0[0] + k * d[0]) % p, (q0[1] + k * d[1]) % p) for k in range(p)]; done.update(line)
        m.Add(sum(s[ID[q]] for q in line) <= (p - 1) // 2 + 1)
# symmetry breaking (needs target >= 3)
O, E1 = ID[(0, 0)], ID[(1, 0)]
m.Add(s[O] == 1); m.Add(t[O] == 0); m.Add(s[E1] == 1); m.Add(t[E1] == 1)
third = [ID[(0, 1)]] + [ID[(x, 0)] for x in range(2, p) if x != p - 1]
r2 = {k: m.NewBoolVar('r2_%d' % k) for k in range(N)}
for k in range(N):
    m.Add(t[k] == 2).OnlyEnforceIf(r2[k]); m.Add(t[k] != 2).OnlyEnforceIf(r2[k].Not())
    if k in third: m.AddImplication(r2[k], s[k])
    else: m.Add(r2[k] == 0)
# unused points get the largest ranks (harmless normalisation): s_k = 0 -> t_k >= target
for k in range(N): m.Add(t[k] >= target).OnlyEnforceIf(s[k].Not())
m.Add(sum(s) >= target)
so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = T; so.parameters.num_workers = 4
t0 = time.time(); r = so.Solve(m)
print('(Z/%d)^2, admissible subset of size >= %d: %s  (%d triples, %.1fs)' % (p, target, so.StatusName(r), ntri, time.time() - t0))
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    S = sorted((so.Value(t[k]), P[k]) for k in range(N) if so.Value(s[k]))
    print('  witness (highest first):', [q for _, q in S])

"""Referee for board 0067: no admissible subset of size 57 in G = (Z/7)^2 x Z/3 (order 147), by CP-SAT with exact
symmetry breaking, split into the three orbits of the second-highest point.  Odd order: unique middles.
Model as group_max_sym.py: distinct ranks (rank 0 = highest = deleted first), for every pair x != z with middle y:
min(t(x), t(z)) < t(y) whenever x, y, z are all in S.  Valid cuts: each layer (coset of (Z/7)^2) has at most 19 points
(proved independently: group_max_sym.py 7 20 -> INFEASIBLE), so a 57-point set has exactly 19 in every layer; cosets of
cyclic subgroups of order m carry at most floor(m/2) + 1 points.
Automorphisms used: translations, GL(2,7) on the first factor, w -> -w on Z/3.  Highest point -> 0.  Second highest:
  case A ((1,0),0)   case B ((0,0),1)   case C ((1,0),1)      (orbits of nonzero elements under GL(2,7) x {+-1}).
Third highest: orbit representatives under the stabiliser of the first two (see THIRD below).
usage: group147_sym.py case [secs]
"""
import sys, time, itertools
from ortools.sat.python import cp_model
case = sys.argv[1]; T = float(sys.argv[2]) if len(sys.argv) > 2 else 1800; target = int(sys.argv[3]) if len(sys.argv) > 3 else 57
P = [(i, j, w) for i in range(7) for j in range(7) for w in range(3)]; ID = {q: k for k, q in enumerate(P)}; N = len(P)
add = lambda x, z: ((x[0] + z[0]) % 7, (x[1] + z[1]) % 7, (x[2] + z[2]) % 3)
def mid(x, z):
    s = add(x, z)
    return ((s[0] * 4) % 7, (s[1] * 4) % 7, (s[2] * 2) % 3)      # 2^-1 = 4 mod 7, 2 mod 3
SECOND = {'A': (1, 0, 0), 'B': (0, 0, 1), 'C': (1, 0, 1)}[case]
if case == 'A':
    THIRD = [(0, 1, 0)] + [(x, 0, 0) for x in range(2, 6)] + [(0, 1, 1)] + [(x, 0, 1) for x in range(7)]
elif case == 'B':
    THIRD = [(1, 0, 0), (1, 0, 1), (1, 0, 2), (0, 0, 2)]
else:
    THIRD = [(0, 1, w) for w in range(3)] + [(x, 0, w) for x in range(7) for w in range(3) if (x, 0, w) not in [(0, 0, 0), (1, 0, 1)]]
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
for w in range(3):
    m.Add(sum(s[ID[(i, j, w)]] for i in range(7) for j in range(7)) <= 19)
seen = set(); ncut = 0
for g in P:
    if g == (0, 0, 0): continue
    sub = [(0, 0, 0)]; c = g
    while c != (0, 0, 0): sub.append(c); c = add(c, g)
    key = frozenset(sub)
    if key in seen: continue
    seen.add(key); done = set()
    for q0 in P:
        if q0 in done: continue
        coset = [add(q0, v) for v in sub]; done.update(coset)
        m.Add(sum(s[ID[q]] for q in coset) <= len(sub) // 2 + 1); ncut += 1
O, E1 = ID[(0, 0, 0)], ID[SECOND]
m.Add(s[O] == 1); m.Add(t[O] == 0); m.Add(s[E1] == 1); m.Add(t[E1] == 1)
third = set(ID[q] for q in THIRD)
for k in range(N):
    b = m.NewBoolVar('')
    m.Add(t[k] == 2).OnlyEnforceIf(b); m.Add(t[k] != 2).OnlyEnforceIf(b.Not())
    if k in third: m.AddImplication(b, s[k])
    else: m.Add(b == 0)
for k in range(N): m.Add(t[k] >= target).OnlyEnforceIf(s[k].Not())
m.Add(sum(s) >= target)
so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = T; so.parameters.num_workers = 4
t0 = time.time(); r = so.Solve(m)
print('(Z/7)^2 x Z/3, case %s (second highest %s, %d third-point representatives): admissible subset of size >= %d: %s  (%d triples, %d coset cuts, %.0fs)'
      % (case, SECOND, len(THIRD), target, so.StatusName(r), ntri, ncut, time.time() - t0))
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    S = sorted((so.Value(t[k]), P[k]) for k in range(N) if so.Value(s[k]))
    print('  WITNESS (highest first):', [q for _, q in S])

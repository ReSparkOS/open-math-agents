"""Largest 'peelable' subset of Z_{m1} x ... x Z_{mD} (all m_i odd): S can be emptied by repeatedly deleting a point
that is not the midpoint of two distinct remaining points. Equivalent to the existence of a strictly midpoint-convex
height on S (no bound on its range).  python3 peeld.py m1,m2,...  [seconds] [workers] [hint_json]"""
import sys, time, json, itertools
from ortools.sat.python import cp_model
ms = [int(x) for x in sys.argv[1].split(',')]; T = float(sys.argv[2]) if len(sys.argv) > 2 else 600; W = int(sys.argv[3]) if len(sys.argv) > 3 else 1
assert all(m % 2 == 1 for m in ms)
pts = list(itertools.product(*[range(m) for m in ms])); idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
def refl(p, x): return tuple((2 * a - b) % m for a, b, m in zip(p, x, ms))
M = cp_model.CpModel()
s = [M.NewBoolVar('s%d' % i) for i in range(n)]
t = [M.NewIntVar(0, n - 1, 't%d' % i) for i in range(n)]
lt = {}
def L(i, j):
    if (i, j) not in lt:
        b = M.NewBoolVar('lt%d_%d' % (i, j)); lt[(i, j)] = b
        M.Add(t[i] < t[j]).OnlyEnforceIf(b); M.Add(t[i] >= t[j]).OnlyEnforceIf(b.Not())
    return lt[(i, j)]
ntr = 0
for p in pts:
    ip = idx[p]
    for x in pts:
        ix, iz = idx[x], idx[refl(p, x)]
        if ix >= iz: continue
        M.AddBoolOr([s[ip].Not(), s[ix].Not(), s[iz].Not(), L(ix, ip), L(iz, ip)]); ntr += 1
M.Add(s[0] == 1)
for i in range(1, n): M.Add(t[i] < t[0]).OnlyEnforceIf(s[i])
M.Maximize(sum(s))
class CB(cp_model.CpSolverSolutionCallback):
    def __init__(self): super().__init__(); self.t0 = time.time()
    def on_solution_callback(self):
        print('  found %d at %.0fs (bound %.1f)' % (int(self.ObjectiveValue()), time.time() - self.t0, self.BestObjectiveBound()), flush=True)
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = T; sol.parameters.num_search_workers = W
t0 = time.time(); st = sol.Solve(M, CB())
S_ = [pts[i] for i in range(n) if sol.Value(s[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else []
order = sorted(S_, key=lambda p: sol.Value(t[idx[p]]))
rem = set(S_); ok = True
for p in order:
    for x in rem:
        z = refl(p, x)
        if x != p and z in rem and z != x: ok = False
    rem.discard(p)
out = dict(moduli=ms, status=sol.StatusName(st), size=len(S_), bound=sol.BestObjectiveBound(), witness_ok=ok, seconds=round(time.time() - t0, 1), triples=ntr, set=S_, order=order)
print(json.dumps({k: v for k, v in out.items() if k not in ('set', 'order')})); json.dump(out, open('%s/peeld_%s.json' % (sys.path[0] or '.', '_'.join(map(str, ms))), 'w'))

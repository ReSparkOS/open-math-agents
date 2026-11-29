"""Height-free test with a cap: the largest subset S of Z_{m1} x ... x Z_{mD} (odd moduli) that carries an integer
height with values in [0, K] and h(x) + h(z) - 2 h(y) >= 1 on every progression x, y, z inside S (x != z).
python3 peelcap.py m1,m2,... K seconds workers [hint.json]"""
import sys, time, json, itertools
from ortools.sat.python import cp_model
ms = [int(x) for x in sys.argv[1].split(',')]; K = int(sys.argv[2]); T = float(sys.argv[3]); W = int(sys.argv[4])
pts = list(itertools.product(*[range(m) for m in ms])); idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
inv2 = [pow(2, -1, m) for m in ms]
def mid(x, z): return tuple(((a + b) * i) % m for a, b, i, m in zip(x, z, inv2, ms))
M = cp_model.CpModel()
s = [M.NewBoolVar('s%d' % i) for i in range(n)]; h = [M.NewIntVar(0, K, 'h%d' % i) for i in range(n)]
ntr = 0
for i in range(n):
    for j in range(i + 1, n):
        y = idx[mid(pts[i], pts[j])]
        M.Add(h[i] + h[j] - 2 * h[y] >= 1).OnlyEnforceIf([s[i], s[j], s[y]]); ntr += 1
for i in range(n): M.Add(h[i] == 0).OnlyEnforceIf(s[i].Not())
M.Add(s[0] == 1)                                          # translation symmetry
if len(sys.argv) > 5:
    hint = json.load(open(sys.argv[5])); hs = {tuple(p): v for p, v in hint}
    for i, p in enumerate(pts):
        M.AddHint(s[i], 1 if p in hs else 0)
        if p in hs: M.AddHint(h[i], hs[p])
M.Maximize(sum(s))
class CB(cp_model.CpSolverSolutionCallback):
    def __init__(self): super().__init__(); self.t0 = time.time()
    def on_solution_callback(self): print('  found %d at %.0fs' % (int(self.ObjectiveValue()), time.time() - self.t0), flush=True)
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = T; sol.parameters.num_search_workers = W
t0 = time.time(); st = sol.Solve(M, CB())
ok = st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
S_ = [(pts[i], sol.Value(h[i])) for i in range(n) if ok and sol.Value(s[i])]
hv = dict(S_); bad = 0
for (x, hx), (z, hz) in itertools.combinations(S_, 2):
    y = mid(x, z)
    if y in hv and hx + hz - 2 * hv[y] < 1: bad += 1
out = dict(moduli=ms, cap=K, status=sol.StatusName(st), size=len(S_), bound=sol.BestObjectiveBound(), violations=bad, max_height=max(hv.values()) if hv else None, seconds=round(time.time() - t0, 1))
print(json.dumps(out), flush=True); json.dump(dict(out, set=S_), open('%s/peelcap_%s_K%d.json' % (sys.path[0], '_'.join(map(str, ms)), K), 'w'))

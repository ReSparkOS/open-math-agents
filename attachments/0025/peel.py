"""Largest 'peelable' subset of (Z/m)^2 (m odd): S can be emptied by repeatedly deleting a point that is not the
midpoint of two distinct remaining points. Equivalent to the existence of a height f on S with
f(y) < (f(x)+f(z))/2 for all x != z in S with x+z = 2y, y in S (take f decreasing fast in deletion order).
python3 peel.py m [seconds] [workers]"""
import sys, time, json
from ortools.sat.python import cp_model
m = int(sys.argv[1]); T = float(sys.argv[2]) if len(sys.argv) > 2 else 600; W = int(sys.argv[3]) if len(sys.argv) > 3 else 1
assert m % 2 == 1
pts = [(a, b) for a in range(m) for b in range(m)]; idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
inv2 = pow(2, -1, m)
M = cp_model.CpModel()
s = [M.NewBoolVar('s%d' % i) for i in range(n)]
t = [M.NewIntVar(0, n - 1, 't%d' % i) for i in range(n)]
lt = {}
def L(i, j):  # t[i] < t[j]
    if (i, j) not in lt:
        b = M.NewBoolVar('lt%d_%d' % (i, j)); lt[(i, j)] = b
        M.Add(t[i] < t[j]).OnlyEnforceIf(b); M.Add(t[i] >= t[j]).OnlyEnforceIf(b.Not())
    return lt[(i, j)]
ntr = 0
for p in pts:
    ip = idx[p]
    for x in pts:
        z = ((2 * p[0] - x[0]) % m, (2 * p[1] - x[1]) % m)
        ix, iz = idx[x], idx[z]
        if ix >= iz: continue  # unordered pair, x != z (ix == iz iff x == p)
        M.AddBoolOr([s[ip].Not(), s[ix].Not(), s[iz].Not(), L(ix, ip), L(iz, ip)]); ntr += 1
# translation symmetry: the point deleted last may be taken to be the origin
M.Add(s[0] == 1)
for i in range(1, n): M.Add(t[i] < t[0]).OnlyEnforceIf(s[i])
M.Maximize(sum(s))
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = T; sol.parameters.num_search_workers = W
t0 = time.time(); st = sol.Solve(M)
S_ = [pts[i] for i in range(n) if sol.Value(s[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else []
order = sorted(S_, key=lambda p: sol.Value(t[idx[p]])) if S_ else []
# independent verification of the witness by peeling in the reported order
rem = set(S_); ok = True
for p in order:
    for x in rem:
        z = ((2 * p[0] - x[0]) % m, (2 * p[1] - x[1]) % m)
        if x != p and z in rem and z != x: ok = False
    rem.discard(p)
out = dict(m=m, status=sol.StatusName(st), size=len(S_), bound=sol.BestObjectiveBound(), witness_ok=ok, seconds=round(time.time() - t0, 1), triples=ntr, set=S_, order=order)
print(json.dumps(out)); json.dump(out, open('%s/peel_%d.json' % (sys.path[0] or '.', m), 'w'))

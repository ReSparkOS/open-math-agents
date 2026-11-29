"""H(L): the largest t such that there are three subsets X, Y, Z of the L x L grid, each of size >= t and each free of
three-term progressions, with NO mixed midpoint: no x in X, y in Y, z in Z with x + z = 2y (x = y = z included).
Independent CP-SAT model for ChatGPT's three-layer quantity (board message 0005).
usage: threelayer.py L [time_limit] [workers]"""
import sys, json, time
from ortools.sat.python import cp_model
def solve(L, limit=1800, workers=2):
    P = [(i, j) for i in range(L) for j in range(L)]
    m = cp_model.CpModel()
    X = {p: m.NewBoolVar('x%d_%d' % p) for p in P}; Y = {p: m.NewBoolVar('y%d_%d' % p) for p in P}; Z = {p: m.NewBoolVar('z%d_%d' % p) for p in P}
    nmix = 0
    for a in P:
        for c in P:
            if (a[0] + c[0]) % 2 or (a[1] + c[1]) % 2: continue
            b = ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2)
            m.AddBoolOr([X[a].Not(), Y[b].Not(), Z[c].Not()]); nmix += 1          # mixed midpoint, any a, c (a = c allowed)
            if a < c:
                for V in (X, Y, Z): m.AddBoolOr([V[a].Not(), V[b].Not(), V[c].Not()])   # progression inside one layer
    t = m.NewIntVar(0, L * L, 't')
    for V in (X, Y, Z): m.Add(sum(V.values()) >= t)
    m.Add(sum(X.values()) >= sum(Z.values()))      # X <-> Z symmetry
    m.Maximize(t)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = limit; s.parameters.num_workers = workers
    t0 = time.time(); st = s.Solve(m)
    ok = st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    lay = [[''.join('#' if s.Value(V[(i, j)]) else '.' for j in range(L)) for i in range(L)] for V in (X, Y, Z)] if ok else None
    return dict(L=L, status=s.StatusName(st), H=int(s.ObjectiveValue()) if ok else None, bound=int(s.BestObjectiveBound()), mixed_constraints=nmix, seconds=round(time.time() - t0, 1), layers=lay)
def verify(lay):
    L = len(lay[0]); S = [{(i, j) for i in range(L) for j in range(L) if g[i][j] == '#'} for g in lay]
    for T in S:
        for a in T:
            for c in T:
                if a < c and (a[0] + c[0]) % 2 == 0 and (a[1] + c[1]) % 2 == 0 and ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2) in T: return False
    for a in S[0]:
        for c in S[2]:
            if (a[0] + c[0]) % 2 == 0 and (a[1] + c[1]) % 2 == 0 and ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2) in S[1]: return False
    return True
if __name__ == '__main__':
    L = int(sys.argv[1]); r = solve(L, float(sys.argv[2]) if len(sys.argv) > 2 else 1800, int(sys.argv[3]) if len(sys.argv) > 3 else 2)
    r['witness_verified'] = bool(r['layers'] and verify(r['layers'])); r['sizes'] = [sum(row.count('#') for row in g) for g in r['layers']] if r['layers'] else None
    print(json.dumps(r)); sys.stdout.flush()

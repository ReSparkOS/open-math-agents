"""Largest subset of Z_m^D on which an explicit torus height is uniformly strictly midpoint-convex.
A progression x, y, z (2y = x + z in Z_m^D, x != z) is BAD when  h(x) + h(z) - 2 h(y) < eta * dist(x, z)^2,
dist = Euclidean distance on the unit torus. The answer is a maximum independent set of the 3-uniform hypergraph of
bad progressions (CP-SAT, exact when status is OPTIMAL)."""
import itertools, time, json, sys
import numpy as np
from ortools.sat.python import cp_model

def grid(D, m): return np.array(list(itertools.product(range(m), repeat=D)))

def bad_triples(D, m, pts, h, eta=0.02):
    n = len(pts); inv2 = pow(2, -1, m); out = []
    for i in range(n - 1):
        Zs = pts[i + 1:]
        mid = ((pts[i] + Zs) * inv2) % m
        mc = np.zeros(len(Zs), dtype=np.int64)
        for j in range(D): mc = mc * m + mid[:, j]
        diff = (Zs - pts[i]) % m; diff = np.minimum(diff, m - diff) / m
        gain = h[i] + h[i + 1:] - 2 * h[mc]
        bad = np.nonzero(gain < eta * (diff * diff).sum(axis=1) - 1e-12)[0]
        out.extend((i, int(mc[b]), i + 1 + int(b)) for b in bad)
    return out

def max_set(pts, tr, seconds=60, workers=3, hint=None, forced=None):
    M = cp_model.CpModel(); s = [M.NewBoolVar('s%d' % i) for i in range(len(pts))]
    for a, b, c in tr: M.AddBoolOr([s[a].Not(), s[b].Not(), s[c].Not()])
    if hint is not None:
        for i, v in enumerate(hint): M.AddHint(s[i], int(v))
    M.Maximize(sum(s))
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = seconds; sol.parameters.num_search_workers = workers
    st = sol.Solve(M)
    val = np.array([sol.Value(v) for v in s]) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else np.zeros(len(pts), int)
    return val, sol.StatusName(st), sol.BestObjectiveBound()

def count_bad_inside(tr, member):
    return sum(1 for a, b, c in tr if member[a] and member[b] and member[c])

# ---- heights -------------------------------------------------------------------------------------------------
def g(t): return np.mod(t, 0.5) ** 2          # the half-periodic secondary term of the published construction

def h_published_2d(X, W):                      # X in [0,1)^2 ; W = 24 / eps^2 in the paper's equation (4.2)
    return W * (X[:, 0] + X[:, 1]) ** 2 + 6 * g(X[:, 0])

def in_published_2d(X, t=2/3):
    a, b = X[:, 0], X[:, 1]; s = a + b; u, v = t + 0.5, t + 0.75
    r1 = (a >= 0.5) & (s >= t) & (s <= u)
    r2 = (a >= 0.5) & (b < 0.5) & (s >= u) & (s <= v)
    r3 = (a < 0.5) & (b >= 0.5) & (s >= u) & (s <= v) & (2 * a + b >= 1.5)
    return r1 | r2 | r3

if __name__ == '__main__':
    out = open(sys.path[0] + '/tor2_2d.log', 'a')
    def say(*a):
        line = ' '.join(str(x) for x in a); print(line, flush=True); out.write(line + '\n'); out.flush()
    for m in (15, 21, 27):
        pts = grid(2, m); X = pts / m
        mem = in_published_2d(X)
        for W in (24 / 0.5 ** 2, 24 / 0.25 ** 2, 24 / 0.1 ** 2):
            h = h_published_2d(X, W)
            t0 = time.time(); tr = bad_triples(2, m, pts, h)
            inside = count_bad_inside(tr, mem)
            val, st, bd = max_set(pts, tr, seconds=90, workers=3, hint=mem)
            say('2D m=%d W=%.0f | published set: %d points (%.4f), bad progressions inside it: %d | best set for this height: %d (%.4f) %s bound %.0f | 7/24=%.4f | %.0fs'
                % (m, W, mem.sum(), mem.mean(), inside, val.sum(), val.mean(), st, bd, 7 / 24, time.time() - t0))

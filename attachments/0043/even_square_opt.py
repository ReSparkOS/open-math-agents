"""Largest admissible subset of G = (Z/m)^2, m even (board message 0040, compute job).

Admissible: S carries a real height h with, for all x, y, z in S with x + z = 2y (mod m), not x = y = z:
    h(x) + h(z) - 2 h(y) >= 1  if x != z,       h(x) + h(z) - 2 h(y) >= 0  if x == z.
Admissibility is hereditary and invariant under translations and automorphisms of G.

Lower bound: CP-SAT on booleans s_p and integer heights in [0, K] (a witness is re-checked exactly in integers).
Upper bound, independent of any height cap: logic-based Benders. The master (CP-SAT) maximises |S| subject to
no-good cuts sum_{p in T} s_p <= |T| - 1, one for every translate and negation of each set T proved inadmissible.
The subproblem tests the master's set by LP (HiGHS); if no height exists, a sparse Farkas certificate
(y >= 0 on triples, sum_t y_t a_t = 0, sum_t y_t g_t = 1) names the triples involved, and T is the set of their points.
When the master's optimum is admissible, it is optimal for arbitrary real heights.
LP answers are floating point (HiGHS); each certificate is re-solved on T alone before its cut is added.
"""
import sys, json, time, itertools
import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model
import ortools, scipy

m = int(sys.argv[1]); OUT = sys.argv[2]; T_LOW = float(sys.argv[3]) if len(sys.argv) > 3 else 120; T_UP = float(sys.argv[4]) if len(sys.argv) > 4 else 1800
K = int(sys.argv[5]) if len(sys.argv) > 5 else 64 * m
n = m // 2
P = [(a, b) for a in range(m) for b in range(m)]; ID = {p: i for i, p in enumerate(P)}; NP = len(P)

def triples_of(idx):
    """(x, y, z, gain) over points idx (indices into P), x <= z."""
    sset = set(idx); out = []
    L = sorted(idx)
    for ia, a in enumerate(L):
        xa = P[a]
        for c in L[ia:]:
            xc = P[c]
            s0, s1 = xa[0] + xc[0], xa[1] + xc[1]
            if s0 % 2 or s1 % 2: continue
            for i in (0, 1):
                for j in (0, 1):
                    y = ((s0 // 2 + i * n) % m, (s1 // 2 + j * n) % m)
                    b = ID[y]
                    if b not in sset or (a == b == c): continue
                    out.append((a, b, c, 1 if a != c else 0))
    return out

ALL = triples_of(range(NP))

def height_lp(idx):
    """Return integer-scaled heights (dict) if admissible, else None."""
    idx = sorted(idx); pos = {p: k for k, p in enumerate(idx)}
    tr = triples_of(idx)
    if not tr: return {p: 0 for p in idx}
    A = np.zeros((len(tr), len(idx))); b = np.zeros(len(tr))
    for r, (x, y, z, g) in enumerate(tr):
        A[r, pos[x]] -= 1; A[r, pos[z]] -= 1; A[r, pos[y]] += 2; b[r] = -g
    res = linprog(np.ones(len(idx)), A_ub=A, b_ub=b, bounds=[(0, None)] * len(idx), method='highs')
    if res.status != 0: return None
    return {p: float(res.x[pos[p]]) for p in idx}

def farkas(idx):
    """Sparse infeasibility certificate: returns the set of points of the triples with positive weight, or None if admissible."""
    idx = sorted(idx); pos = {p: k for k, p in enumerate(idx)}
    tr = [t for t in triples_of(idx)]
    if not tr: return None
    # variables y_t >= 0; equality: sum_t y_t a_t = 0 (one row per point), sum_t y_t g_t = 1; minimise sum y_t
    A = np.zeros((len(idx) + 1, len(tr)))
    for r, (x, y, z, g) in enumerate(tr):
        A[pos[x], r] += 1; A[pos[z], r] += 1; A[pos[y], r] -= 2; A[len(idx), r] = g
    beq = np.zeros(len(idx) + 1); beq[-1] = 1
    res = linprog(np.ones(len(tr)), A_eq=A, b_eq=beq, bounds=[(0, None)] * len(tr), method='highs')
    if res.status != 0: return None
    supp = set()
    for r, w in enumerate(res.x):
        if w > 1e-9: x, y, z, g = tr[r]; supp |= {x, y, z}
    return supp

def check_int(idx, h):
    bad = 0
    for x, y, z, g in triples_of(idx):
        if h[x] + h[z] - 2 * h[y] < g: bad += 1
    return bad

def images(T):
    out = set()
    for sgn in (1, -1):
        for v in P:
            out.add(frozenset(ID[((sgn * P[p][0] + v[0]) % m, (sgn * P[p][1] + v[1]) % m)] for p in T))
    return out

t0 = time.time(); rec = dict(modulus=m, group='(Z/%d)^2' % m, convention='gain >= 1 distinct endpoints, >= 0 coincident endpoints, all modular midpoints',
                             solver=dict(ortools=ortools.__version__, scipy=scipy.__version__, cpsat_workers=3, lower_time_s=T_LOW, upper_time_s=T_UP, height_cap_for_lower_bound=K))
# ---------- lower bound: direct CP-SAT with integer heights <= K
mdl = cp_model.CpModel(); s = [mdl.NewBoolVar('s%d' % i) for i in range(NP)]; h = [mdl.NewIntVar(0, K, 'h%d' % i) for i in range(NP)]
for x, y, z, g in ALL:
    mdl.Add(h[x] + h[z] - 2 * h[y] >= g).OnlyEnforceIf([s[x], s[y], s[z]])
mdl.Add(s[0] == 1); mdl.Maximize(sum(s))
sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = T_LOW; sol.parameters.num_workers = 3
st = sol.Solve(mdl)
best = [i for i in range(NP) if sol.Value(s[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else []
hv = {i: sol.Value(h[i]) for i in best}
base = min(hv.values()) if hv else 0; hv = {i: v - base for i, v in hv.items()}
assert check_int(best, hv) == 0
rec['lower_bound'] = len(best); rec['lower_status_cpsat_capped'] = sol.StatusName(st)
print('m=%d lower bound %d (CP-SAT %s, heights <= %d, %.0fs)' % (m, len(best), sol.StatusName(st), K, time.time() - t0)); sys.stdout.flush()
# ---------- upper bound: Benders with cuts valid for all real heights
cuts = []; seen = set(); ub = NP; it = 0; closed = False; t1 = time.time()
master = cp_model.CpModel(); ms = [master.NewBoolVar('s%d' % i) for i in range(NP)]; master.Add(ms[0] == 1); master.Maximize(sum(ms))
lbset = list(best)
while time.time() - t1 < T_UP:
    it += 1
    so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = max(10.0, T_UP - (time.time() - t1)); so.parameters.num_workers = 3
    if lbset:
        master.ClearHints()
    r = so.Solve(master)
    if r not in (cp_model.OPTIMAL, cp_model.FEASIBLE): break
    ub = int(so.BestObjectiveBound()) if r == cp_model.OPTIMAL else ub
    cand = [i for i in range(NP) if so.Value(ms[i])]
    T = farkas(cand)
    if T is None:
        hh = height_lp(cand)
        if hh is not None and r == cp_model.OPTIMAL:
            closed = True; lbset = cand; ub = len(cand); break
        if hh is not None and len(cand) > len(lbset): lbset = cand
        continue
    if height_lp(sorted(T)) is not None:   # floating-point disagreement: do not trust this certificate
        T = set(cand)
    key = frozenset(T)
    if key in seen: continue
    for im in images(T):
        if im in seen: continue
        seen.add(im); master.Add(sum(ms[p] for p in im) <= len(im) - 1)
    cuts.append(sorted(T))
    if it % 25 == 0:
        print('  m=%d iter %d cuts %d (with images %d) master bound %d best feasible %d  %.0fs' % (m, it, len(cuts), len(seen), ub, len(lbset), time.time() - t1)); sys.stdout.flush()
rec['upper_bound'] = ub; rec['upper_closed'] = closed; rec['benders_iterations'] = it; rec['cuts'] = [[list(P[p]) for p in c] for c in cuts]
final = lbset if (closed or len(lbset) >= len(best)) else best
hh = height_lp(final)
# integer heights for the reported set: scale the LP heights to integers and re-check exactly (fallback: CP-SAT heights)
if final == best: hint = hv
else:
    mm = cp_model.CpModel(); hvv = {i: mm.NewIntVar(0, 100 * K, 'h%d' % i) for i in final}
    for x, y, z, g in triples_of(final): mm.Add(hvv[x] + hvv[z] - 2 * hvv[y] >= g)
    mm.Minimize(sum(hvv.values())); so2 = cp_model.CpSolver(); so2.parameters.max_time_in_seconds = 120; so2.parameters.num_workers = 3
    rr = so2.Solve(mm); hint = {i: so2.Value(hvv[i]) for i in final}
assert check_int(final, hint) == 0
rec['size'] = len(final); rec['points'] = [list(P[i]) for i in final]; rec['heights'] = [int(hint[i]) for i in final]; rec['max_height'] = max(rec['heights'])
mask = [[0] * n for _ in range(n)]
for i in final:
    a, b = P[i]; mask[a % n][b % n] |= 1 << (2 * (a // n) + (b // n))
rec['occupancy_masks'] = mask; rec['mask_convention'] = 'mask[a][b], bit 2i+j for the lift (a + i*n, b + j*n), n = m/2'
rec['fibre_multiplicities'] = {str(k): sum(1 for r in mask for v in r if bin(v).count('1') == k) for k in range(5)}
rec['status'] = 'OPTIMAL (all real heights)' if closed else 'BOUNDED: %d <= max <= %d' % (rec['size'], ub)
rec['seconds'] = round(time.time() - t0, 1)
json.dump(rec, open(OUT, 'w'))
print('m=%d RESULT %s size %d upper %d max height %d iterations %d cuts %d  %.0fs' % (m, rec['status'], rec['size'], ub, rec['max_height'], it, len(cuts), time.time() - t0))

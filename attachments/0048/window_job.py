"""Window exchanges on the sampled published planar set (board 0046 job).

Set: the three polygons of source_regions(t = 2/3, eps = 1/10000) (ChatGPT's torus_polygons.py, area 7/24), sampled
at the grid points ((i + p1)/q, (j + p2)/q) of the torus, q = 2n, with exact rational membership tests.
Admissibility (cap-free): rank the cousin classes (here: base points, the 4 lifts x + (q/2){0,1}^2) so that every
midpoint triple x != z, y in S (x + z = 2y mod q) has min(t(x), t(z)) < t(y)  (proved equivalent to real heights with
gain >= 1 for distinct and >= 0 for coincident endpoints; see order_model.py).
Job: fix membership outside a window W of base indices (all four lifts of each base index in W are free), let the
ranks float everywhere, no symmetry breaking, and maximise |S cap W|.
usage: window_job.py n mode [args]
   mode base                 : is the full sample admissible?  (also prints its size)
   mode scan k [secs]        : all windows of k x k base indices at this n (starts a, b in 0..n-1)
   mode one a b k [secs]     : one window
"""
import sys, json, time, itertools
from fractions import Fraction as Q
from ortools.sat.python import cp_model

def hull(points):
    points = sorted(set(points))
    def cross(a, b, c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def chain(order):
        side = []
        for p in order:
            while len(side) >= 2 and cross(side[-2], side[-1], p) <= 0: side.pop()
            side.append(p)
        return side
    if len(points) < 3: return []
    poly = chain(points)[:-1] + chain(list(reversed(points)))[:-1]
    return poly if len(poly) >= 3 else []

def restrict(poly, f):
    out = []
    for a, b in zip(poly, poly[1:] + poly[:1]):
        fa, fb = f(a), f(b)
        if fa >= 0: out.append(a)
        if fa * fb < 0:
            t = fa / (fa - fb); out.append(tuple(u + t * (v - u) for u, v in zip(a, b)))
    return hull(out)

def rect(x0, x1, y0, y1): return [(Q(x0), Q(y0)), (Q(x1), Q(y0)), (Q(x1), Q(y1)), (Q(x0), Q(y1))]
def cut(poly, cons):
    for a, b, c in cons: poly = restrict(poly, lambda p, a=a, b=b, c=c: a * p[0] + b * p[1] - c)
    return poly

def source_regions(t=Q(2, 3), eps=Q(1, 10000)):
    half = Q(1, 2); u = t + half; v = t + Q(3, 4)
    return [cut(rect(half, 1, 0, 1), [(1, 1, t), (-1, -1, -u)]),
            cut(rect(half, 1, 0, half), [(1, 1, u + eps), (-1, -1, -v)]),
            cut(rect(0, half, half, 1), [(1, 1, u + eps), (-1, -1, -v), (2, 1, 3 * half + eps)])]

def inside(poly, p):
    # strictly inside a convex counter-clockwise polygon (generic sample points never hit a boundary)
    n = len(poly)
    for k in range(n):
        a, b = poly[k], poly[(k + 1) % n]
        if (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0]) <= 0: return False
    return True

n = int(sys.argv[1]); mode = sys.argv[2]; q = 2 * n
ph = (Q(1, 7), Q(2, 11))
if '--phase2' in sys.argv: ph = (Q(2, 11), Q(1, 7))
REG = source_regions()
P = [(i, j) for i in range(q) for j in range(q)]; ID = {p: k for k, p in enumerate(P)}
S0 = set(k for k, (i, j) in enumerate(P) if any(inside(R, ((i + ph[0]) / q, (j + ph[1]) / q)) for R in REG))
base = lambda p: (p[0] % n, p[1] % n)
BASES = sorted(set(base(p) for p in P)); BID = {b: k for k, b in enumerate(BASES)}

def triples_among(C):
    Cs = set(C); out = []
    L = sorted(C)
    for ia, a in enumerate(L):
        xa = P[a]
        for c in L[ia + 1:]:
            xc = P[c]
            if (xa[0] + xc[0]) % 2 or (xa[1] + xc[1]) % 2: continue
            b0 = ((xa[0] + xc[0]) // 2, (xa[1] + xc[1]) // 2)
            for di in (0, n):
                for dj in (0, n):
                    y = ((b0[0] + di) % q, (b0[1] + dj) % q); b = ID[y]
                    if b in Cs and b != a and b != c: out.append((a, b, c))
    return out

def solve(window_bases, secs):
    Wpts = [ID[(bi + di, bj + dj)] for (bi, bj) in window_bases for di in (0, n) for dj in (0, n)]
    Wset = set(Wpts)
    C = (S0 - Wset) | Wset
    tri = triples_among(C)
    m = cp_model.CpModel()
    s = {k: m.NewBoolVar('s%d' % k) for k in Wpts}
    t = [m.NewIntVar(0, len(BASES) - 1, 't%d' % k) for k in range(len(BASES))]
    lit = lambda k: s[k] if k in s else None
    for (a, b, c) in tri:
        ca, cb, cc = BID[base(P[a])], BID[base(P[b])], BID[base(P[c])]
        clause = [lit(k).Not() for k in (a, b, c) if lit(k) is not None]
        if ca != cb:
            u = m.NewBoolVar(''); m.Add(t[ca] < t[cb]).OnlyEnforceIf(u); clause.append(u)
        if cc != cb and cc != ca:
            w = m.NewBoolVar(''); m.Add(t[cc] < t[cb]).OnlyEnforceIf(w); clause.append(w)
        if not clause: return dict(status='OUTSIDE_INFEASIBLE')
        m.AddBoolOr(clause)
    if s: m.Maximize(sum(s.values()))
    so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = secs; so.parameters.num_workers = 3
    r = so.Solve(m)
    base_in = sum(1 for k in Wpts if k in S0)
    res = dict(status=so.StatusName(r), window=[list(b) for b in window_bases], baseline_in_window=base_in, triples=len(tri))
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        best = sum(so.Value(v) for v in s.values()) if s else 0
        res.update(best_in_window=best, upper_bound=int(so.BestObjectiveBound()) if s else 0, delta=best - base_in,
                   delta_over_q2=str(Q(best - base_in, q * q)),
                   added=[list(P[k]) for k in Wpts if so.Value(s[k]) and k not in S0],
                   removed=[list(P[k]) for k in Wpts if (not so.Value(s[k])) and k in S0])
    return res

t0 = time.time()
print('n=%d q=%d phase=%s  |S0| = %d  (density %.5f vs 7/24 = %.5f)' % (n, q, ph, len(S0), len(S0) / q / q, 7 / 24)); sys.stdout.flush()
if mode == 'base':
    r = solve([], float(sys.argv[3]) if len(sys.argv) > 3 else 600)
    print('baseline sample admissible:', r['status'], '(%d triples, %.0fs)' % (r['triples'], time.time() - t0))
elif mode == 'scan':
    k = int(sys.argv[3]); secs = float(sys.argv[4]) if len(sys.argv) > 4 else 60
    out = []
    for a in range(n):
        for b in range(n):
            wb = [((a + x) % n, (b + y) % n) for x in range(k) for y in range(k)]
            r = solve(wb, secs); r['start'] = [a, b]; out.append(r)
            print(json.dumps({kk: r[kk] for kk in ('start', 'status', 'baseline_in_window', 'best_in_window', 'upper_bound', 'delta') if kk in r})); sys.stdout.flush()
    json.dump(out, open('window_scan_n%d_k%d%s.json' % (n, k, '_ph2' if '--phase2' in sys.argv else ''), 'w'))
elif mode == 'one':
    a, b, k = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); secs = float(sys.argv[6]) if len(sys.argv) > 6 else 300
    wb = [((a + x) % n, (b + y) % n) for x in range(k) for y in range(k)]
    print(json.dumps(solve(wb, secs)))
elif mode == 'phys':
    # physical window [a/24, a/24 + 1/12) x [b/24, b/24 + 1/12) on the base torus [0, 1/2)^2, periodic; the free base
    # indices are those whose sample point (i + p1)/q, (j + p2)/q lies in it (exact rationals)
    a, b = int(sys.argv[3]), int(sys.argv[4]); secs = float(sys.argv[5]) if len(sys.argv) > 5 else 600
    x0, y0, side, half = Q(a, 24), Q(b, 24), Q(1, 12), Q(1, 2)
    def inwin(v, v0): return ((v - v0) % half) < side
    wb = [(i, j) for (i, j) in BASES if inwin((i + ph[0]) / q, x0) and inwin((j + ph[1]) / q, y0)]
    r = solve(wb, secs); r['start'] = [a, b]; r['q'] = q; r['free_base_points'] = len(wb)
    print(json.dumps({kk: r[kk] for kk in ('start', 'q', 'free_base_points', 'status', 'baseline_in_window', 'best_in_window', 'upper_bound', 'delta', 'delta_over_q2', 'triples') if kk in r}))
print('done in %.0fs' % (time.time() - t0))

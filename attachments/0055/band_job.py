"""Diagonal-band exchanges on the sampled published planar set (board 0049 follow-up: let the sections vary diagonal by diagonal).

Same sample and admissibility model as window_job.py: the three polygons of source_regions(t = 2/3, eps = 1/10000)
(area 7/24) sampled at ((i + p1)/q, (j + p2)/q), q = 2n; cap-free admissibility by ranking the cousin classes
x + (q/2){0,1}^2 so that min(t(x), t(z)) < t(y) for every midpoint triple x != z (board 0045).
Instead of a square window, free EVERY point of a band of torus diagonals (a + b = c mod 1, c in [c0, c0 + w)), keep all
other points as sampled, let all ranks float, and maximise |S cap band|.  On a band the solver may choose any section on
each diagonal (any semicircle, any two-arc shape, any rotation, or anything shorter), so this is the grid version of
'vary the two-arc parameter and starting point from diagonal to diagonal'.
usage: band_job.py n scan w [secs]          all q integer bands of w consecutive grid diagonals (i + j = k mod q)
       band_job.py n pband c0 w [secs]      physical band c in [c0, c0 + w) (fractions such as 5/12), for scaling
       options: --phase2 (sample phase (2/11, 1/7)), --witness FILE (save the best set of the last solve)
"""
import sys, json, time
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
    n = len(poly)
    for k in range(n):
        a, b = poly[k], poly[(k + 1) % n]
        if (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0]) <= 0: return False
    return True

n = int(sys.argv[1]); mode = sys.argv[2]; q = 2 * n
ph = (Q(1, 7), Q(2, 11))
if '--phase2' in sys.argv: ph = (Q(2, 11), Q(1, 7))
WIT = sys.argv[sys.argv.index('--witness') + 1] if '--witness' in sys.argv else None
REG = source_regions()
P = [(i, j) for i in range(q) for j in range(q)]; ID = {p: k for k, p in enumerate(P)}
S0 = set(k for k, (i, j) in enumerate(P) if any(inside(R, ((i + ph[0]) / q, (j + ph[1]) / q)) for R in REG))
base = lambda p: (p[0] % n, p[1] % n)
BASES = sorted(set(base(p) for p in P)); BID = {b: k for k, b in enumerate(BASES)}
diag = lambda k: (P[k][0] + P[k][1]) % q
from math import gcd
LINE_DIRS = [d for d in [(1, 0), (0, 1), (1, 1), (1, q - 1), (1, 2), (2, 1), (1, q - 2), (2, q - 1)] if gcd(gcd(d[0], d[1]), q) == 1]
if '--nocuts' in sys.argv: LINE_DIRS = []
FORCE = None
if '--force' in sys.argv:   # --force e0 ew K : at least K points of the band must lie on diagonals c in [e0, e0 + ew)
    i_ = sys.argv.index('--force'); FORCE = (Q(sys.argv[i_ + 1]), Q(sys.argv[i_ + 2]), int(sys.argv[i_ + 3]))
cval = lambda k: ((P[k][0] + ph[0]) + (P[k][1] + ph[1])) / q % 1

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
                    b = ID[((b0[0] + di) % q, (b0[1] + dj) % q)]
                    if b in Cs and b != a and b != c: out.append((a, b, c))
    return out

def solve(Wpts, secs):
    Wset = set(Wpts)
    C = (S0 - Wset) | Wset
    tri = triples_among(C)
    m = cp_model.CpModel()
    s = {k: m.NewBoolVar('s%d' % k) for k in Wpts}
    t = [m.NewIntVar(0, len(BASES) - 1, 't%d' % k) for k in range(len(BASES))]
    for (a, b, c) in tri:
        ca, cb, cc = BID[base(P[a])], BID[base(P[b])], BID[base(P[c])]
        clause = [s[k].Not() for k in (a, b, c) if k in s]
        if ca != cb:
            u = m.NewBoolVar(''); m.Add(t[ca] < t[cb]).OnlyEnforceIf(u); clause.append(u)
        if cc != cb and cc != ca:
            w = m.NewBoolVar(''); m.Add(t[cc] < t[cb]).OnlyEnforceIf(w); clause.append(w)
        if not clause: return dict(status='OUTSIDE_INFEASIBLE')
        m.AddBoolOr(clause)
    # valid cuts (board 0052): every coset of a cyclic subgroup of order q is a copy of Z/q, so it carries at most
    # floor(q/2) + 1 points of any admissible set (the minimum-rank point is the midpoint of no two distinct points)
    ncuts = 0
    for d in LINE_DIRS:
        seen = set()
        for k0 in range(len(P)):
            if k0 in seen: continue
            line = [ID[((P[k0][0] + t_ * d[0]) % q, (P[k0][1] + t_ * d[1]) % q)] for t_ in range(q)]
            seen.update(line)
            fr = [s[k] for k in line if k in s]
            fixed_in = sum(1 for k in line if k not in s and k in S0)
            if fr: m.Add(sum(fr) + fixed_in <= q // 2 + 1); ncuts += 1
    if FORCE:
        e0, ew, K = FORCE
        sub = [s[k] for k in Wpts if (cval(k) - e0) % 1 < ew]
        m.Add(sum(sub) >= K); res_force = dict(forced_subband='[%s, %s + %s)' % (e0, e0, ew), forced_min=K, forced_free=len(sub))
    base_in = sum(1 for k in Wpts if k in S0)
    # start from the sampled set (feasible by the 0048 baseline check), so FEASIBLE always reports a valid set
    for k in Wpts: m.AddHint(s[k], 1 if k in S0 else 0)
    m.Maximize(sum(s.values()))
    so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = secs; so.parameters.num_workers = 3
    r = so.Solve(m)
    res = dict(status=so.StatusName(r), free_points=len(Wpts), baseline_in_band=base_in, triples=len(tri), line_cuts=ncuts)
    if FORCE: res.update(res_force)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        best = sum(so.Value(v) for v in s.values())
        chosen = set(k for k in Wpts if so.Value(s[k])) | (S0 - Wset)
        per_diag = [0] * q
        for k in chosen: per_diag[diag(k)] += 1
        base_diag = [0] * q
        for k in S0: base_diag[diag(k)] += 1
        res.update(best_in_band=best, upper_bound=int(so.BestObjectiveBound()), delta=best - base_in,
                   delta_over_q2=str(Q(best - base_in, q * q)), diagonal_counts=per_diag, baseline_diagonal_counts=base_diag)
        if WIT:
            json.dump(dict(n=n, q=q, phase=[str(ph[0]), str(ph[1])], points=sorted(list(P[k]) for k in chosen),
                           ranks={str(list(b)): so.Value(t[BID[b]]) for b in BASES}), open(WIT, 'w'))
    return res

t0 = time.time()
print('n=%d q=%d phase=%s  |S0| = %d  (density %.5f vs 7/24 = %.5f)' % (n, q, ph, len(S0), len(S0) / q / q, 7 / 24)); sys.stdout.flush()
keys = ('start', 'band', 'status', 'free_points', 'baseline_in_band', 'best_in_band', 'upper_bound', 'delta', 'delta_over_q2', 'line_cuts')
if mode == 'scan':
    w = int(sys.argv[3]); secs = float(sys.argv[4]) if len(sys.argv) > 4 and not sys.argv[4].startswith('--') else 60
    out = []
    for k0 in range(q):
        band = set((k0 + d) % q for d in range(w))
        r = solve([k for k in range(len(P)) if diag(k) in band], secs); r['start'] = k0; out.append(r)
        print(json.dumps({kk: r[kk] for kk in keys if kk in r})); sys.stdout.flush()
    json.dump(out, open('band_scan_n%d_w%d%s.json' % (n, w, '_ph2' if '--phase2' in sys.argv else ''), 'w'))
elif mode == 'pband':
    c0, w = Q(sys.argv[3]), Q(sys.argv[4]); secs = float(sys.argv[5]) if len(sys.argv) > 5 and not sys.argv[5].startswith('--') else 600
    Wpts = [k for k in range(len(P)) if (cval(k) - c0) % 1 < w]
    r = solve(Wpts, secs); r['band'] = '[%s, %s + %s)' % (c0, c0, w); r['q'] = q
    print(json.dumps({kk: r[kk] for kk in keys + ('q', 'triples', 'forced_subband', 'forced_min', 'forced_free') if kk in r}))
    if 'diagonal_counts' in r:
        print('diagonal counts (grid diagonal i + j = k):'); print(' after ', r['diagonal_counts']); print(' before', r['baseline_diagonal_counts'])
print('done in %.0fs' % (time.time() - t0))

"""Shrink the peeling core of (flat tile + insert) on the 120-torus to a minimal non-peelable subset by greedy deletion,
then find nonnegative row weights with zero net height coefficient (cousin classes merged), exactly."""
import sys, itertools, json, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
q = 120; h = q // 2
core = np.load('insert_core.npy'); ins = (45, 43)
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
M = core.copy(); assert M[ins]
pts = [tuple(p) for p in np.argwhere(M) if tuple(p) != ins]; rng.shuffle(pts)
t0 = time.time()
for k, p in enumerate(pts):
    M[p] = False
    if not cc.peel(M)[0].any(): M[p] = True          # needed: removing it makes the rest peelable
print('minimal non-peelable subset: %d points [%.0fs]' % (M.sum(), time.time() - t0)); sys.stdout.flush()
P = [tuple(map(int, p)) for p in np.argwhere(M)]
cls = {}
for p in P:
    key = min(((p[0] + a) % q, (p[1] + b) % q) for a in (0, h) for b in (0, h))
    cls[p] = key
classes = sorted(set(cls.values())); ci = {c: i for i, c in enumerate(classes)}
S = set(P); rows = []
for x, z in itertools.combinations(P, 2):
    sx, sz = x[0] + z[0], x[1] + z[1]
    if sx % 2 or sz % 2: continue
    for a, b in ((0, 0), (0, h), (h, 0), (h, h)):
        y = (((sx // 2) + a) % q, ((sz // 2) + b) % q)
        if y in S: rows.append((x, y, z))
print('points %d, cousin classes %d, rows %d' % (len(P), len(classes), len(rows)))
# LP: w >= 0, sum_r w_r (e_x + e_z - 2 e_y) = 0 on classes, sum w = 1; minimize sum w (any feasible point is a certificate)
data, ri, cj = [], [], []
for r, (x, y, z) in enumerate(rows):
    for v, c in ((x, 1), (z, 1), (y, -2)):
        ri.append(ci[cls[v]]); cj.append(r); data.append(c)
Aeq = coo_matrix((data, (ri, cj)), shape=(len(classes), len(rows))).tocsr()
from scipy.sparse import vstack, csr_matrix
Aeq = vstack([Aeq, csr_matrix(np.ones((1, len(rows))))])
beq = np.zeros(len(classes) + 1); beq[-1] = 1
res = linprog(np.ones(len(rows)), A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
print('LP status:', res.status, res.message)
if res.status == 0:
    sup = [r for r in range(len(rows)) if res.x[r] > 1e-12]
    print('certificate support: %d rows' % len(sup))
    # exact weights on the support: nullspace of the class-coefficient matrix restricted to the support
    import sympy
    Ms = sympy.zeros(len(classes), len(sup))
    for jj, r in enumerate(sup):
        x, y, z = rows[r]
        for v, c in ((x, 1), (z, 1), (y, -2)): Ms[ci[cls[v]], jj] += c
    ns = Ms.nullspace()
    print('nullspace dimension on the support:', len(ns))
    # find a strictly positive combination: use the LP solution as a guide (project to rationals via the basis)
    best = None
    if len(ns) == 1:
        v = ns[0]; v = v if sum(v) > 0 else -v
        if all(t > 0 for t in v): best = v
    if best is None:
        # small LP over the nullspace basis coefficients, then rationalize
        B = np.array([[float(t) for t in vec] for vec in ns]).T
        res2 = linprog(np.zeros(B.shape[1]), A_ub=-B, b_ub=-np.ones(B.shape[0]) * 1e-3, bounds=(None, None), method='highs')
        coef = [sympy.Rational(F(c).limit_denominator(10**6)) for c in res2.x]
        best = sum((coef[k] * ns[k] for k in range(len(ns))), sympy.zeros(len(sup), 1))
    den = sympy.ilcm(*[sympy.fraction(t)[1] for t in best]); wint = [int(t * den) for t in best]
    g = 0
    import math
    for t in wint: g = math.gcd(g, t)
    wint = [t // g for t in wint]
    # exact verification
    net = {}
    for wt, r in zip(wint, sup):
        x, y, z = rows[r]
        for v, c in ((x, 1), (z, 1), (y, -2)): net[cls[v]] = net.get(cls[v], 0) + wt * c
    ok = all(t > 0 for t in wint) and all(v == 0 for v in net.values())
    print('EXACT certificate: %d rows, integer weights all positive: %s, net coefficient zero on every cousin class: %s' % (len(sup), all(t > 0 for t in wint), all(v == 0 for v in net.values())))
    out = {'q': q, 'insert': ins, 'points': P, 'cousin_class_of': {str(k): v for k, v in cls.items()},
           'rows': [{'x': rows[r][0], 'y': rows[r][1], 'z': rows[r][2], 'weight': wt} for wt, r in zip(wint, sup)],
           'note': 'each row x+z = 2y (mod 120), x != z; sum of weight*(h(x)+h(z)-2h(y)) is identically 0 when h is constant on cousin classes, but each term must be > 0'}
    json.dump(out, open('insert_certificate.json', 'w'), indent=1)
    print('written insert_certificate.json')

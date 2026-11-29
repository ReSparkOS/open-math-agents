"""Exact maximum admissible subset of (Z/m)^d via deletion orders, with no height cap (board 0044 check).

S is admissible (real heights; gain >= 1 for distinct endpoints, >= 0 for coincident ones) if and only if its cousin
classes (points with equal doubles, 2x = 2y) can be ranked by t so that every midpoint triple x != z, y in S with
x + z = 2y has min(t(x), t(z)) < t(y).
  (=>) rank by decreasing height: h(x) + h(z) > 2 h(y) forces max(h(x), h(z)) > h(y); cousins have equal heights,
       because each is a modular midpoint of two copies of the other.
  (<=) put h(s) = 3^(T - t(s)): the larger endpoint weight is at least 3 h(y), so the gain is at least h(y) >= 1;
       cousins get equal heights, so the coincident gain is 0.
CP-SAT: booleans s_p, one integer rank per cousin class, and for each midpoint triple a clause
not(s_x and s_y and s_z) or t_cx < t_cy or t_cz < t_cy.  Symmetry: translate the first-deleted class to contain 0.
usage: order_model.py m d target [seconds]  -> decides whether an admissible set of size >= target exists.
"""
import sys, itertools, time, json
from ortools.sat.python import cp_model
m, d, target = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); T = float(sys.argv[4]) if len(sys.argv) > 4 else 600
P = list(itertools.product(range(m), repeat=d)); ID = {p: i for i, p in enumerate(P)}
dbl = lambda p: tuple((2 * v) % m for v in p)
classes = {}
for p in P: classes.setdefault(dbl(p), []).append(ID[p])
CL = list(classes.values()); cls = {}
for c, members in enumerate(CL):
    for i in members: cls[i] = c
halfs = [tuple(h) for h in itertools.product(*[[0, m // 2] if m % 2 == 0 else [0] for _ in range(d)])]
inv2 = None if m % 2 == 0 else pow(2, -1, m)
triples = []
for a in range(len(P)):
    for c in range(a + 1, len(P)):
        x, z = P[a], P[c]
        s = tuple((x[k] + z[k]) % m for k in range(d))
        if m % 2 == 0:
            if any(((x[k] + z[k]) % 2) for k in range(d)): continue
            base = tuple(((x[k] + z[k]) // 2) % m for k in range(d)); ys = [tuple((base[k] + h[k]) % m for k in range(d)) for h in halfs]
        else:
            ys = [tuple((s[k] * inv2) % m for k in range(d))]
        for y in ys:
            b = ID[y]
            if b != a and b != c: triples.append((a, b, c))
mdl = cp_model.CpModel()
sv = [mdl.NewBoolVar('s%d' % i) for i in range(len(P))]
tv = [mdl.NewIntVar(0, len(CL) - 1, 't%d' % c) for c in range(len(CL))]
for (a, b, c) in triples:
    ca, cb, cc = cls[a], cls[b], cls[c]
    lits = [sv[a].Not(), sv[b].Not(), sv[c].Not()]
    if ca != cb:
        u = mdl.NewBoolVar(''); mdl.Add(tv[ca] < tv[cb]).OnlyEnforceIf(u); lits.append(u)
    if cc != cb and cc != ca:
        w = mdl.NewBoolVar(''); mdl.Add(tv[cc] < tv[cb]).OnlyEnforceIf(w); lits.append(w)
    mdl.AddBoolOr(lits)
# translation symmetry: the origin's class is ranked first (deleted first) and the origin is in S
c0 = cls[ID[tuple([0] * d)]]
mdl.Add(sv[ID[tuple([0] * d)]] == 1)
for c in range(len(CL)): mdl.Add(tv[c0] <= tv[c])
mdl.Add(sum(sv) >= target)
so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = T; so.parameters.num_workers = 3
t0 = time.time(); r = so.Solve(mdl)
print('(Z/%d)^%d  size >= %d : %s  (%d points, %d cousin classes, %d triples, %.1fs)' % (m, d, target, so.StatusName(r), len(P), len(CL), len(triples), time.time() - t0))
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    S = [i for i in range(len(P)) if so.Value(sv[i])]
    t = {i: so.Value(tv[cls[i]]) for i in S}; Tm = max(t.values())
    h = {i: 3 ** (Tm - t[i]) for i in S}
    bad = sum(1 for (a, b, c) in triples if a in h and b in h and c in h and h[a] + h[c] - 2 * h[b] < 1)
    # coincident triples: x == z, y a cousin of x
    badc = sum(1 for i in S for j in S if i != j and cls[i] == cls[j] and 2 * h[i] - 2 * h[j] < 0)
    print('  witness of size %d; integer heights 3^(T-t) re-checked: %d distinct-endpoint violations, %d coincident violations' % (len(S), bad, badc))
    json.dump(dict(m=m, d=d, points=[list(P[i]) for i in S], heights=[h[i] for i in S]), open('order_witness_m%d_d%d_%d.json' % (m, d, len(S)), 'w'))

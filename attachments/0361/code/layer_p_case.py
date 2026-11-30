"""Timing probe for (b): layer 0 = 19-class rep A (fixed), |layer1| = 19, |layer2| >= 18,
plus the first deleted point p fixed (p in F and exposed in F). Rounds encoding (R = 55
rounds for F minus p) or core blocking. Usage: layer_p_case.py cls p_layer p_h0 p_h1 method"""
import sys, time, json, random
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from group import Group, mask
import sat_rounds
from cegar import bits, minimal_core
ci, pl, a, b, method = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
G = Group([7, 7, 3]); n = G.n
cat = json.load(open('../data/catalogue19.json'))
A = set(G.idx[(u, v, 0)] for (u, v) in cat['classes'][ci]['rep'])
layers = [[q for q, e in enumerate(G.elems) if e[2] == v] for v in range(3)]
p = G.idx[(a, b, pl)]
assert pl != 0 or p in A
pbm = [[] for _ in range(n)]
for (x0, y, z) in G.rows: pbm[y].append((x0, z))
t0 = time.time()
if method == 'rounds':
    sat_rounds._made.clear()
    Ain = sorted(A - {p}); lo = [19 - (pl == 1), 18 - (pl == 2)]
    cnf, x, pool = sat_rounds.build(G, 55, R=55, canon=True, total=False,
        layer_bounds=[(layers[1], lo[0], lo[0]), (layers[2], lo[1], 19 - (pl == 2))],
        fixed_in=Ain, fixed_out=[q for q in layers[0] if q not in A] + [p])
    for (u, w) in pbm[p]: cnf.append([-x[u], -x[w]])
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        r = s.solve()
else:
    from pysat.formula import IDPool
    x = list(range(1, n + 1)); vp = IDPool(start_from=n + 1); s = Solver(name='cadical195')
    for q in layers[0]: s.add_clause([x[q]] if q in A else [-x[q]])
    s.add_clause([x[p]])
    for c in CardEnc.equals([x[q] for q in layers[1]], bound=19, vpool=vp).clauses: s.add_clause(c)
    for c in CardEnc.atleast([x[q] for q in layers[2]], bound=18, vpool=vp).clauses: s.add_clause(c)
    for (u, w) in pbm[p]: s.add_clause([-x[u], -x[w]])
    rng = random.Random(1); cores = set()
    while True:
        r = s.solve()
        if not r: break
        m = s.get_model(); F = mask(q for q in range(n) if m[q] > 0); K = G.kernel(F)
        if not K: break
        for _ in range(4):
            C = minimal_core(G, K, rng)
            if C not in cores: cores.add(C); s.add_clause([-x[q] for q in bits(C)])
print(json.dumps(dict(cls=ci, p=[a, b, pl], method=method, result='SAT' if r else 'UNSAT', secs=round(time.time() - t0, 1))), flush=True)

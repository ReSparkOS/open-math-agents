"""Method C: catalogue split. A peelable F in H x Z/3 with |F| >= 56 has layer sizes
19,19,18 or 19,19,19 (each layer <= 19 by F1). An affine map of Z/3 permutes the layers
so that layers 0 and 1 have 19 points; an affine map of H (applied to all layers) sends
layer 0 to one of the 89 class representatives (data/catalogue19.json).
For each representative A: layer 0 = A exactly, |layer 1| = 19, |layer 2| >= LO2.
Peelability by lazy minimal-core blocking (exact). Usage: layers56.py LO2 out.jsonl"""
import sys, os, time, json, random
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask
from cegar import bits, minimal_core

lo2 = int(sys.argv[1]); out = open(sys.argv[2], 'w')
G = Group([7, 7, 3]); n = G.n
cat = json.load(open('../data/catalogue19.json'))
assert cat['n_classes'] == 89
reps = list(enumerate(cat['classes']))
sh = os.environ.get('SHARD')
if sh:
    i, m = map(int, sh.split('/')); reps = reps[i::m]
layers = [[q for q, e in enumerate(G.elems) if e[2] == v] for v in range(3)]
rng = random.Random(3); cores = set()
for ci, cl in reps:
    A = set(G.idx[(a, b, 0)] for (a, b) in cl['rep'])
    assert len(A) == 19
    x = list(range(1, n + 1)); vp = IDPool(start_from=n + 1)
    s = Solver(name='cadical195')
    for q in layers[0]: s.add_clause([x[q]] if q in A else [-x[q]])
    for c in CardEnc.equals([x[q] for q in layers[1]], bound=19, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(c)
    for c in CardEnc.atleast([x[q] for q in layers[2]], bound=lo2, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(c)
    for c in CardEnc.atmost([x[q] for q in layers[2]], bound=19, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(c)
    for C in cores: s.add_clause([-x[q] for q in bits(C)])
    t0 = time.time(); it = 0; new = 0; res = None; F = None
    while True:
        it += 1
        if not s.solve(): res = 'UNSAT'; break
        mdl = s.get_model(); Fm = mask(q for q in range(n) if mdl[q] > 0)
        K = G.kernel(Fm)
        if K == 0: res = 'SAT'; F = bits(Fm); break
        for _ in range(4):
            C = minimal_core(G, K, rng)
            if C not in cores: cores.add(C); new += 1; s.add_clause([-x[q] for q in bits(C)])
    s.delete()
    rec = dict(cls=ci, result=res, secs=round(time.time() - t0, 1), iters=it, newcores=new, pool=len(cores))
    if F:
        assert G.peelable(mask(F)); rec['F'] = [G.elems[q] for q in F]; rec['size'] = len(F)
    out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
print('DONE', flush=True)

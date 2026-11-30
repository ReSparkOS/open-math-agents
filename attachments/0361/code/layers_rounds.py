"""Method A on the catalogue split: rounds encoding (sat_rounds.py, R = 56 rounds, canonical)
with layer 0 fixed to class representative A, |layer 1| = 19, LO2 <= |layer 2| <= 19.
Usage: layers_rounds.py LO2 out.jsonl [class indices...]  (SHARD=i/m env also works)"""
import sys, os, time, json
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from group import Group, mask
import sat_rounds

lo2 = int(sys.argv[1]); out = open(sys.argv[2], 'w')
G = Group([7, 7, 3]); n = G.n
cat = json.load(open('../data/catalogue19.json')); assert cat['n_classes'] == 89
idxs = [int(v) for v in sys.argv[3:]] or list(range(89))
sh = os.environ.get('SHARD')
if sh:
    i, m = map(int, sh.split('/')); idxs = idxs[i::m]
layers = [[q for q, e in enumerate(G.elems) if e[2] == v] for v in range(3)]
R = 19 + 19 + lo2
for ci in idxs:
    A = set(G.idx[(a, b, 0)] for (a, b) in cat['classes'][ci]['rep'])
    sat_rounds._made.clear()
    cnf, x, pool = sat_rounds.build(G, R, R=R, canon=True, total=False,
        layer_bounds=[(layers[1], 19, 19), (layers[2], lo2, 19)],
        fixed_in=sorted(A), fixed_out=[q for q in layers[0] if q not in A])
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        rec = dict(cls=ci, result='SAT' if ok else 'UNSAT', secs=round(time.time() - t0, 1), clauses=len(cnf.clauses))
        if ok:
            mm = set(l for l in s.get_model() if l > 0)
            F = [q for q in range(n) if x[q] in mm]
            assert G.peelable(mask(F)); rec['F'] = [G.elems[q] for q in F]; rec['size'] = len(F)
    out.write(json.dumps(rec) + '\n'); out.flush(); print(rec, flush=True)
print('DONE', flush=True)

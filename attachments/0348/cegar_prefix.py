"""Method B with the same case split: for each orbit rep of the first k deleted
points, SAT over x_p only (cardinality + prefix-exposure clauses), and lazily
block minimal cores found by the peeling routine in group.py. No height or
round variables at all."""
import sys, time, json, os, random
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask
from symm import agl_perms, prefix_reps
from cegar import bits, minimal_core

def case(G, target, prefix, layers, layerhi, rng, limit_s):
    n = G.n; x = list(range(1, n + 1)); pool = IDPool(start_from=n + 1)
    s = Solver(name='cadical195')
    for p in prefix: s.add_clause([x[p]])
    for cl in CardEnc.atleast(x, bound=target, vpool=pool, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    if layerhi:
        for L in layers:
            for cl in CardEnc.atmost([x[p] for p in L], bound=layerhi, vpool=pool, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    pbm = [[] for _ in range(n)]
    for (a, y, c) in G.rows: pbm[y].append((a, c))
    for i, p in enumerate(prefix):
        earlier = set(prefix[:i])
        for (a, c) in pbm[p]:
            if a in earlier or c in earlier: continue
            s.add_clause([-x[a], -x[c]])
    t0 = time.time(); it = 0; ncores = 0; seen = set()
    while True:
        it += 1
        if not s.solve(): return 'UNSAT', None, time.time() - t0, it, ncores
        m = s.get_model(); F = mask(i for i in range(n) if m[i] > 0)
        K = G.kernel(F)
        if K == 0: return 'SAT', bits(F), time.time() - t0, it, ncores
        for _ in range(4):
            C = minimal_core(G, K, rng)
            if C not in seen:
                seen.add(C); ncores += 1; s.add_clause([-x[p] for p in bits(C)])
        if time.time() - t0 > limit_s: return 'TIMEOUT', None, time.time() - t0, it, ncores

if __name__ == '__main__':
    mods = [int(v) for v in sys.argv[1].split(',')]
    from driver import parse_blocks
    blocks = parse_blocks(sys.argv[2]); target = int(sys.argv[3]); k = int(sys.argv[4])
    layerhi = int(sys.argv[5]) if sys.argv[5] != '0' else None
    limit = float(sys.argv[6]); logp = sys.argv[7]
    G = Group(mods); perms = agl_perms(G, blocks)
    layers = [[i for i, e in enumerate(G.elems) if e[-1] == v] for v in range(mods[-1])]
    cases = list(prefix_reps(perms, G.n, k))
    sh = os.environ.get('SHARD')
    if sh:
        i, mm = map(int, sh.split('/')); cases = cases[i::mm]
    rng = random.Random(7); log = open(logp, 'w')
    print(f'G={mods} target={target} k={k} cases={len(cases)}', flush=True)
    for pre, st in cases:
        res, F, dt, it, nc = case(G, target, list(pre), layers, layerhi, rng, limit)
        if F: assert G.peelable(mask(F)) and len(F) >= target
        rec = dict(prefix=[G.elems[p] for p in pre], result=res, secs=round(dt, 1), iters=it, cores=nc)
        log.write(json.dumps(rec) + '\n'); log.flush(); print(rec, flush=True)

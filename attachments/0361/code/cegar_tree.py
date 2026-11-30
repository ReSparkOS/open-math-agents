"""Method B, adaptive: like cegar_prefix.py, but a case that exceeds T seconds is split
on the orbit (under its stabilizer) of the next deleted point. Every core found is
valid for all sets, so a pool of cores is shared across all cases in this process.
Case-split correctness: every peelable F has a deletion sequence; its first k points,
moved by a group element to the orbit representative, give a case that contains it."""
import sys, time, json, os, random
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask
from symm import agl_perms, orbit_reps
from cegar import bits, minimal_core

def run_case(G, target, prefix, layers, layerhi, rng, limit_s, pool_cores, pbm):
    n = G.n; x = list(range(1, n + 1)); vp = IDPool(start_from=n + 1)
    s = Solver(name='cadical195')
    for p in prefix: s.add_clause([x[p]])
    for cl in CardEnc.atleast(x, bound=target, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    if layerhi:
        for L in layers:
            for cl in CardEnc.atmost([x[p] for p in L], bound=layerhi, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    for i, p in enumerate(prefix):
        earlier = set(prefix[:i])
        for (a, c) in pbm[p]:
            if a in earlier or c in earlier: continue
            s.add_clause([-x[a], -x[c]])
    for C in pool_cores: s.add_clause([-x[q] for q in bits(C)])
    t0 = time.time(); it = 0; new = 0
    while True:
        it += 1
        left = limit_s - (time.time() - t0)
        if left <= 0: s.delete(); return 'TIMEOUT', None, time.time() - t0, it, new
        # time-limited solve via conflict budgets (pysat interrupt is not reliable here)
        r = None
        while True:
            s.conf_budget(20000)
            r = s.solve_limited()
            if r is not None or time.time() - t0 > limit_s: break
        if r is None: s.delete(); return 'TIMEOUT', None, time.time() - t0, it, new
        if r is False: s.delete(); return 'UNSAT', None, time.time() - t0, it, new
        m = s.get_model(); F = mask(i for i in range(n) if m[i] > 0)
        K = G.kernel(F)
        if K == 0: s.delete(); return 'SAT', bits(F), time.time() - t0, it, new
        for _ in range(4):
            C = minimal_core(G, K, rng)
            if C not in pool_cores:
                pool_cores.add(C); new += 1; s.add_clause([-x[q] for q in bits(C)])

if __name__ == '__main__':
    mods = [int(v) for v in sys.argv[1].split(',')]
    from driver import parse_blocks
    blocks = parse_blocks(sys.argv[2]); target = int(sys.argv[3]); k0 = int(sys.argv[4])
    layerhi = int(sys.argv[5]) if sys.argv[5] != '0' else None
    T = float(sys.argv[6]); logp = sys.argv[7]
    G = Group(mods); perms = agl_perms(G, blocks)
    layers = [[i for i, e in enumerate(G.elems) if e[-1] == v] for v in range(mods[-1])]
    pbm = [[] for _ in range(G.n)]
    for (a, y, c) in G.rows: pbm[y].append((a, c))
    # top-level cases with stabilizers
    def children(prefix, stab):
        rest = [q for q in range(G.n) if q not in prefix]
        for q in orbit_reps(stab, rest):
            yield prefix + [q], stab[stab[:, q] == q]
    top = [([], perms)]
    for _ in range(k0):
        top = [c for (p, st) in top for c in children(p, st)]
    sh = os.environ.get('SHARD')
    if sh:
        i, mm = map(int, sh.split('/')); top = top[i::mm]
    rng = random.Random(11); log = open(logp, 'w'); pool_cores = set()
    print(f'G={mods} target={target} k0={k0} top cases={len(top)} T={T}', flush=True)
    stack = list(reversed(top)); leaves = 0; t_start = time.time(); sat = None
    while stack:
        pre, st = stack.pop()
        res, F, dt, it, new = run_case(G, target, pre, layers, layerhi, rng, T, pool_cores, pbm)
        rec = dict(prefix=[G.elems[p] for p in pre], result=res, secs=round(dt, 1), iters=it, newcores=new, pool=len(pool_cores))
        if F:
            assert G.peelable(mask(F)) and len(F) >= target
            rec['F'] = [G.elems[p] for p in F]
        log.write(json.dumps(rec) + '\n'); log.flush(); print(rec, flush=True)
        if res == 'TIMEOUT':
            kids = list(children(pre, st))
            stack.extend(reversed(kids))
        elif res == 'SAT':
            sat = F
            if os.environ.get('STOP_ON_SAT'): break
        else:
            leaves += 1
    print('DONE', 'SAT' if sat else 'ALL UNSAT', 'leaves', leaves, 'cores', len(pool_cores), f'wall {time.time()-t_start:.0f}s', flush=True)

"""Enumerate all peelable t-point subsets of H = (Z/7)^2 up to AGL(2,7).
Case split: orbit reps (p1,p2,p3) of the first three deleted points (6 cases).
In a case, SAT over x_p with |F| = t, p1..p3 in F, prefix-exposure clauses, and lazy
minimal-core blocking (exact peelability). When a set is found, its whole orbit is
computed; every image that also satisfies this case's constraints (contains the prefix
and the prefix is a valid deletion start) is blocked. At the start of each case, the
same is done for every class found in earlier cases. Classes are identified by a
canonical form (lexicographically least sorted image), so duplicates would be caught.
Usage: enum_layers.py t out.json
Parallel variant: K=4 SHARD=i/m env; writes each class as a jsonl line to out.json.part (merge by canonical key)."""
import sys, time, json, random
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask
from symm import agl_perms, prefix_reps
from cegar import bits, minimal_core

t = int(sys.argv[1]); outp = sys.argv[2]
G = Group([7, 7]); n = G.n
perms = agl_perms(G, [((0, 1), 7)])
pbm = [[] for _ in range(n)]
for (a, y, c) in G.rows: pbm[y].append((a, c))
def canon(pts):
    imgs = np.sort(perms[:, pts], axis=1)
    i = np.lexsort(imgs.T[::-1])[0]
    return tuple(int(v) for v in imgs[i]), imgs
def prefix_ok(S, pre):
    rem = set(S)
    for p in pre:
        if p not in rem: return False
        rem.discard(p)
        for (a, c) in pbm[p]:
            if a in rem and c in rem: return False
    return True
rng = random.Random(9); cores = set()
classes = {}  # canon -> dict
t0 = time.time()
import os
cases = list(prefix_reps(perms, n, int(os.environ.get('K', '3'))))
sh = os.environ.get('SHARD')
if sh:
    _i, _m = map(int, sh.split('/')); cases = cases[_i::_m]
part = open(outp + '.part', 'w')
for pre, st in cases:
    pre = list(pre)
    x = list(range(1, n + 1)); vp = IDPool(start_from=n + 1)
    s = Solver(name='cadical195')
    for c in CardEnc.equals(x, bound=t, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(c)
    for p in pre: s.add_clause([x[p]])
    for i, p in enumerate(pre):
        earlier = set(pre[:i])
        for (a, c) in pbm[p]:
            if a in earlier or c in earlier: continue
            s.add_clause([-x[a], -x[c]])
    for C in cores: s.add_clause([-x[q] for q in bits(C)])
    def block(imgs):
        has = np.ones(len(imgs), bool)
        for p in pre: has &= (imgs == p).any(axis=1)
        nb = 0
        for row in imgs[has]:
            S = [int(v) for v in row]
            if prefix_ok(S, pre): s.add_clause([-x[q] for q in S]); nb += 1
        return nb
    for key in list(classes):
        block(np.sort(perms[:, list(key)], axis=1))
    found = 0
    while True:
        if not s.solve(): break
        m = s.get_model(); F = mask(i for i in range(n) if m[i] > 0)
        K = G.kernel(F)
        if K:
            for _ in range(4):
                C = minimal_core(G, K, rng)
                if C not in cores: cores.add(C); s.add_clause([-x[q] for q in bits(C)])
            continue
        key, imgs = canon(bits(F))
        assert key not in classes, 'duplicate class: blocking bug'
        orbit = len(np.unique(imgs, axis=0))
        classes[key] = dict(rep=[G.elems[q] for q in key], orbit=orbit, rounds=G.peel_rounds(mask(key)))
        part.write(json.dumps(dict(key=list(key), orbit=orbit)) + '\n'); part.flush()
        block(imgs); found += 1
        if len(classes) % 100 == 0:
            print(f'  classes {len(classes)} {time.time()-t0:.0f}s', flush=True)
    s.delete()
    print('case', [G.elems[p] for p in pre], 'new classes', found, 'total', len(classes), f'{time.time()-t0:.0f}s', flush=True)
total = sum(c['orbit'] for c in classes.values())
json.dump(dict(t=t, n_classes=len(classes), total_labelled=total, classes=list(classes.values())), open(outp, 'w'))
print('t', t, 'CLASSES', len(classes), 'LABELLED', total, f'{time.time()-t0:.0f}s', flush=True)

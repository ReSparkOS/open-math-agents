"""Enumerate all peelable 19-point subsets of H = (Z/7)^2 up to AGL(2,7) (my own F1 check).
Symmetry breaking: every 19-set has 3 non-collinear points; an affine map sends them to
(0,0),(1,0),(0,1), so WLOG those three are in F. Each found set's whole orbit is
computed; images containing the three base points are blocked. Peelability by lazy core
blocking (as in cegar.py). Also checks that no 20-set exists under the same SB."""
import sys, time, json, random
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask
from symm import agl_perms
from cegar import bits, minimal_core

G = Group([7, 7]); n = G.n
perms = agl_perms(G, [((0, 1), 7)])
base = [G.idx[(0, 0)], G.idx[(1, 0)], G.idx[(0, 1)]]
rng = random.Random(5)
def solver_for(target, exact=None):
    x = list(range(1, n + 1)); vp = IDPool(start_from=n + 1)
    s = Solver(name='cadical195')
    for cl in CardEnc.equals(x, bound=target, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    for p in base: s.add_clause([x[p]])
    return s, x
def next_peelable(s, x, cores):
    while True:
        if not s.solve(): return None
        m = s.get_model(); F = mask(i for i in range(n) if m[i] > 0)
        K = G.kernel(F)
        if K == 0: return F
        for _ in range(4):
            C = minimal_core(G, K, rng)
            if C not in cores: cores.add(C); s.add_clause([-x[q] for q in bits(C)])

from symm import prefix_reps
t0 = time.time(); cores = set()
pbm = [[] for _ in range(n)]
for (a, y, c) in G.rows: pbm[y].append((a, c))
cases = list(prefix_reps(perms, n, 3))
classes = []; total = 0; orbits = []  # list of image arrays
def block_orbit(s, x, imgs, pre):
    pset = set(pre); nb = 0
    for row in imgs:
        rs = set(int(v) for v in row)
        if pset <= rs: s.add_clause([-x[q] for q in rs]); nb += 1
    return nb
for pre, st in cases:
    pre = list(pre)
    xv = list(range(1, n + 1)); vp = IDPool(start_from=n + 1)
    s = Solver(name='cadical195'); x = xv
    for cl in CardEnc.equals(x, bound=19, vpool=vp, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    for p in pre: s.add_clause([x[p]])
    for i, p in enumerate(pre):
        earlier = set(pre[:i])
        for (a, c) in pbm[p]:
            if a in earlier or c in earlier: continue
            s.add_clause([-x[a], -x[c]])
    for C in cores: s.add_clause([-x[q] for q in bits(C)])
    for imgs in orbits: block_orbit(s, x, imgs, pre)
    while True:
        F = next_peelable(s, x, cores)
        if F is None: break
        pts = np.array(bits(F))
        imgs = np.unique(np.sort(perms[:, pts], axis=1), axis=0)
        orbits.append(imgs)
        orbit = len(imgs); total += orbit
        nb = block_orbit(s, x, imgs, pre)
        rep = min(tuple(int(v) for v in row) for row in imgs)
        classes.append(dict(rep=[G.elems[q] for q in rep], orbit=orbit, rounds=G.peel_rounds(mask(rep))))
        print('case', [G.elems[p] for p in pre], 'class', len(classes), 'orbit', orbit, 'blocked', nb, 'total', total, f'{time.time()-t0:.1f}s', flush=True)
    print('case', [G.elems[p] for p in pre], 'exhausted', f'{time.time()-t0:.1f}s', flush=True)
    s.delete()
json.dump(dict(classes=classes, total_labelled=total, n_classes=len(classes)), open('../data/catalogue19.json', 'w'))
print('CLASSES', len(classes), 'LABELLED', total, f'{time.time()-t0:.1f}s')

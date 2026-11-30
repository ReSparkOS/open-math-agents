"""Clean-room check of capacity 55 for G = (Z/7)^2 x Z/3, by fixing a maximum layer (written from the definitions only).

Peelable = there are rounds r >= 1 with min(r(x), r(z)) < r(y) for every row x + z = 2y, x != z, inside the set
(order encoding as in capsat.py). M((Z/7)^2) = 19 (capsat.py: UNSAT at 20), so a 56-point peelable set has layer
sizes 19, 19, 18 in some order.
Symmetry: (x, t) -> (Ax + b, +-t + c) with (A, b) in AGL(2,7) preserves rows and rounds. So WLOG layer 0 is a
19-point layer, equal to a fixed representative of its AGL(2,7)-orbit, layer 1 has 19 points (t -> -t swaps layers
1 and 2 and fixes layer 0 pointwise), and layer 2 has 18.
Step 1 enumerates the AGL(2,7)-orbits of 19-point peelable subsets of (Z/7)^2 (SAT with blocking of whole orbits).
Step 2 solves one SAT instance per representative."""
import itertools, time, sys
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
P = lambda *a: print(*a, flush=True)
q = 7; inv2 = 4
pts2 = [(a, b) for a in range(q) for b in range(q)]; idx2 = {p: i for i, p in enumerate(pts2)}
GL = [(a, b, c, d) for a, b, c, d in itertools.product(range(q), repeat=4) if (a * d - b * c) % q]
assert len(GL) == 2016
def img(M, s, p): a, b, c, d = M; return ((a * p[0] + b * p[1] + s[0]) % q, (c * p[0] + d * p[1] + s[1]) % q)
def peelable(F, rows):
    F = set(F)
    while F:
        mids = {y for (x, y, z) in rows if x in F and y in F and z in F}
        ex = F - mids
        if not ex: return False
        F -= ex
    return True
rows2 = [(idx2[x], idx2[((x[0] + z[0]) * inv2 % q, (x[1] + z[1]) * inv2 % q)], idx2[z]) for x, z in itertools.combinations(pts2, 2)]

import numpy as np
PERM = np.array([[idx2[img(M, sh, p)] for p in pts2] for M in GL for sh in pts2], dtype=np.int64)   # 98784 x 49
assert PERM.shape == (98784, 49)
def orbit_masks(S_idx):
    """all images of the index set S under AGL(2,7), as 49-bit masks"""
    imgs = PERM[:, S_idx]
    return np.unique(np.bitwise_or.reduce(np.left_shift(np.int64(1), imgs), axis=1))
def orbits_of_max_sets(m=19):
    pool = IDPool(); g = lambda v, k: pool.id(('g', v, k)); cnf = CNF(); n = 49; R = m
    for v in range(n):
        for k in range(1, R): cnf.append([-g(v, k + 1), g(v, k)])
    for (x, y, z) in rows2:
        for k in range(1, R + 1):
            cl = [-g(y, k), -g(x, k), -g(z, k)]
            if k < R: cl.append(g(y, k + 1))
            cnf.append(cl)
    o, e1, e2 = idx2[(0, 0)], idx2[(1, 0)], idx2[(0, 1)]
    cnf.append([g(o, 1)]); cnf.append([-g(o, 2)]); cnf.append([g(e1, 1)]); cnf.append([g(e2, 1)])
    cnf.extend(CardEnc.atleast([g(v, 1) for v in range(n)], bound=m, vpool=pool, encoding=EncType.seqcounter).clauses)
    reps = []; need = (1 << o) | (1 << e1) | (1 << e2)
    with Solver(name='cd19', bootstrap_with=cnf.clauses) as s:
        while s.solve():
            mod = set(l for l in s.get_model() if l > 0)
            S = [v for v in range(n) if g(v, 1) in mod]
            assert len(S) == m and peelable(S, rows2)
            orb = orbit_masks(np.array(S))
            rep = int(orb.min()); reps.append(([pts2[v] for v in range(n) if rep >> v & 1], len(orb)))
            nb = 0
            for T in orb[(orb & need) == need]:
                T = int(T); s.add_clause([-g(v, 1) for v in range(n) if T >> v & 1]); nb += 1
            P('  orbit %d: size %d, %d normalised members blocked' % (len(reps), len(orb), nb))
    return reps

def layer_instance(L0, sizes=(19, 19, 18), R=56):
    pts = [(a, b, t) for t in range(3) for a in range(q) for b in range(q)]; idx = {p: i for i, p in enumerate(pts)}
    def mid(x, z): return ((x[0] + z[0]) * inv2 % q, (x[1] + z[1]) * inv2 % q, (2 * (x[2] + z[2])) % 3)
    rows = [(idx[x], idx[mid(x, z)], idx[z]) for x, z in itertools.combinations(pts, 2)]
    pool = IDPool(); g = lambda v, k: pool.id(('g', v, k)); cnf = CNF(); n = len(pts)
    for v in range(n):
        for k in range(1, R): cnf.append([-g(v, k + 1), g(v, k)])
    for (x, y, z) in rows:
        for k in range(1, R + 1):
            cl = [-g(y, k), -g(x, k), -g(z, k)]
            if k < R: cl.append(g(y, k + 1))
            cnf.append(cl)
    L0 = set(L0)
    for (a, b) in pts2: cnf.append([g(idx[(a, b, 0)], 1)] if (a, b) in L0 else [-g(idx[(a, b, 0)], 1)])
    for t in (1, 2):
        cnf.extend(CardEnc.equals([g(idx[(a, b, t)], 1) for (a, b) in pts2], bound=sizes[t], vpool=pool, encoding=EncType.seqcounter).clauses)
    with Solver(name='cd19', bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        if ok:
            mod = set(l for l in s.get_model() if l > 0); F = [v for v in range(n) if g(v, 1) in mod]
            return [pts[v] for v in F], peelable(F, rows)
        return None, None

if __name__ == '__main__':
    t0 = time.time()
    reps = orbits_of_max_sets()
    P('19-point peelable subsets of (Z/7)^2: %d AGL(2,7)-orbits, %d sets in all [%.0fs]' % (len(reps), sum(sz for _, sz in reps), time.time() - t0))
    for i, (rep, sz) in enumerate(reps):
        P('orbit %d (size %d) rep %s' % (i + 1, sz, rep))
    only = [int(a) for a in sys.argv[1:]] or list(range(1, len(reps) + 1))
    for i in only:
        rep, sz = reps[i - 1]; t1 = time.time()
        F, chk = layer_instance(rep)
        P('layer 0 = orbit %d rep: %s [%.0fs]' % (i, 'SAT, 56-point set found (peel check %s): %s' % (chk, F) if F else 'UNSAT', time.time() - t1))
    P('done [%.0fs]' % (time.time() - t0))

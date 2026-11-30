"""Method B: lazy core blocking (independent of the height/rounds encoding).
F is peelable iff F contains no nonempty 'core' K (every point of K is the midpoint
of two distinct points of K): the peeling of F stops exactly at the largest core in F.
SAT over x_p only; each non-peelable candidate yields minimal cores to block."""
import sys, time, random
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from group import Group, mask

def bits(m):
    out = []
    while m:
        b = m & -m; out.append(b.bit_length() - 1); m ^= b
    return out

def minimal_core(G, K, rng):
    pts = bits(K); rng.shuffle(pts)
    for p in pts:
        if K >> p & 1:
            k2 = G.kernel(K & ~(1 << p))
            if k2: K = k2
    return K

def run(G, target, fixed_in=(), layer_bounds=(), extra=None, verbose=True, seed=1, limit_s=None):
    rng = random.Random(seed)
    pool = IDPool(start_from=G.n + 1)
    x = list(range(1, G.n + 1))
    s = Solver(name='cadical195')
    for cl in CardEnc.atleast(x, bound=target, vpool=pool, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    for (pts, lo, hi) in layer_bounds:
        lits = [x[p] for p in pts]
        if lo:
            for cl in CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.totalizer).clauses: s.add_clause(cl)
        if hi is not None and hi < len(pts):
            for cl in CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.totalizer).clauses: s.add_clause(cl)
    for p in fixed_in: s.add_clause([x[p]])
    for cl in (extra or []): s.add_clause(cl)
    cores = set(); it = 0; t0 = time.time()
    while True:
        it += 1
        if not s.solve():
            if verbose: print(f'UNSAT after {it} iters, {len(cores)} cores, {time.time()-t0:.1f}s', flush=True)
            return None, cores
        m = s.get_model()
        F = mask(i for i in range(G.n) if m[i] > 0)
        K = G.kernel(F)
        if K == 0:
            if verbose: print(f'SAT after {it} iters, {len(cores)} cores, {time.time()-t0:.1f}s', flush=True)
            return bits(F), cores
        # block several minimal cores found inside this K
        for rep in range(4):
            C = minimal_core(G, K, rng)
            if C not in cores:
                cores.add(C); s.add_clause([-x[p] for p in bits(C)])
        if verbose and it % 2000 == 0:
            print(f'  iter {it}, cores {len(cores)}, {time.time()-t0:.1f}s', flush=True)
        if limit_s and time.time() - t0 > limit_s:
            print('time limit'); return 'TIMEOUT', cores

if __name__ == '__main__':
    mods = [int(a) for a in sys.argv[1].split(',')]
    target = int(sys.argv[2])
    G = Group(mods)
    fixed = []
    if len(sys.argv) > 3 and sys.argv[3] == 'sb2d':
        fixed = [G.idx[(0, 0)], G.idx[(1, 0)], G.idx[(0, 1)]]
    F, cores = run(G, target, fixed_in=fixed)
    print(mods, target, 'result', F)
